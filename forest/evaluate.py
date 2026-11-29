"""Evaluate measured-flux marginal likelihoods using prepared independent QMC particles."""
from pathlib import Path
import hashlib
import tempfile
import os
import fcntl
from zipfile import BadZipFile
import scipy
import numpy as np
from scipy.special import logsumexp
from scipy.linalg import cho_factor,cho_solve

from .gas import ForestGrid, REF_COS,HISTORY_NAMES


def update_arrays(digest, *arrays):
    for item in arrays:
        value = np.ascontiguousarray(item)
        digest.update(repr((value.shape, value.dtype.str)).encode() + b'\0')
        digest.update(value.data)


def save_npz_atomic(path, **arrays):
    with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
        pending = Path(tmp)/'result.npz'
        np.savez_compressed(pending, **arrays)
        os.replace(pending, path)


def identical_cold_rows(mass, transfers, aux):
    cold = np.flatnonzero(np.isposinf(mass))
    if len(cold) < 2:
        return cold[:0]
    other = cold[1:]
    return other[np.all(transfers[other] == transfers[cold[0]], axis=1)
                 & np.all(aux[other] == aux[cold[0]], axis=1)]


class ForestLikelihood:
    """Return log marginal likelihoods per spectrum, gas history, method and QMC replicate."""
    def __init__(self, grid_path, particles, nrep=None, histories=HISTORY_NAMES):
        self.grid=ForestGrid(grid_path)
        self.histories=tuple(histories)
        self.files=[]
        for h in self.histories:
            self.files.append(sorted(Path(particles).glob(h+'_[0-9]*.npz'))[:nrep])
        if not self.files[0] or len({len(x) for x in self.files})!=1:
            raise ValueError('All requested histories must have the same nonzero number of independent integrations')
        self.reps=len(self.files[0])
        self.gas=[]; self.lw=[]; self.splits=[0]
        for fs in self.files:
            for fn in fs:
                with np.load(fn) as d:
                    self.gas.append(d['gas'])
                    self.lw.append(d['logw'])
                    self.splits.append(self.splits[-1]+len(self.gas[-1]))
        self.gas=np.concatenate(self.gas)
        self.lw=np.concatenate(self.lw)
        self._center_cache={}
        self.cell=np.array([.002,.003,.032])
        tag=hashlib.sha256(Path(__file__).with_name('gas.py').read_bytes())
        tag.update(Path(__file__).read_bytes())
        tag.update(repr((np.__version__, scipy.__version__)).encode())
        update_arrays(tag, self.gas, self.cell, REF_COS, self.grid.hydro,
                      self.grid.cos_templates, *self.grid.templates,
                      [self.grid.like.epsilon_astro, self.grid.like.exponent_astro])
        self._cache_dir=Path(particles).parent/'gas-cache'/tag.hexdigest()
        score_tag=tag.copy()
        for path in (Path(__file__).with_suffix('.cc'), Path(__file__).with_name('adapter.py'),
                     Path(grid_path)/'abgd_reference.py', Path(grid_path)/'abgd_settings.data'):
            score_tag.update(hashlib.sha256(path.read_bytes()).digest())
        score_tag.update(repr(self.histories).encode())
        update_arrays(score_tag, self.lw, self.splits, self.grid.like.k, self.grid.spec,
                      self.grid.raw, self.grid.K, self.grid.center, self.grid.const)
        self.checkpoint_context=score_tag.hexdigest()
        self._cache_dir.mkdir(parents=True,exist_ok=True)
        self._stiffness=np.ascontiguousarray(self.grid.K)
        redshift_bin=np.arange(28)//7
        if np.any(self._stiffness[redshift_bin[:,None]!=redshift_bin[None,:]]):
            raise ValueError('The scorer assumes the four public redshift covariance blocks.')
        self._library=self._build()
        self.grid._regularized=cho_factor(self.grid.spec @ self.grid.spec.T+.1*np.eye(len(self.grid.spec)))

    def cached_evaluate(self, path, ids, k, transfers, aux, methods):
        np.testing.assert_allclose(k, self.grid.like.k)
        methods=tuple(methods)
        key=hashlib.sha256(self.checkpoint_context.encode())
        key.update(repr(methods).encode())
        update_arrays(key, ids, k, transfers, aux)
        signature=key.hexdigest()
        shape=(len(ids), len(self.histories), len(methods), self.reps)
        if path.is_file():
            try:
                with np.load(path, allow_pickle=False) as prior:
                    if 'signature' in prior and prior['signature'].item()==signature:
                        values = prior['logL']
                        if values.shape == shape and np.isfinite(values).all():
                            return values
            except (BadZipFile, EOFError, KeyError, ValueError):
                pass
        values = self.evaluate(transfers, *aux.T, methods=methods)
        if values.shape != shape or not np.isfinite(values).all():
            raise ValueError('Invalid likelihood output')
        save_npz_atomic(path, signature=signature, logL=values)
        return values

    def _build(self):
        import ctypes as ct
        import subprocess
        src=Path(__file__).parent/'evaluate.cc'
        self._tmp=tempfile.TemporaryDirectory(prefix='forest-likelihood-lib-')
        lib=Path(self._tmp.name)/'evaluate.so'
        subprocess.run(['c++','-std=c++17','-O3','-shared','-fPIC',str(src),'-o',str(lib)],check=True)
        dll=ct.CDLL(str(lib))
        f=ct.c_double; dptr=np.ctypeslib.ndpointer(dtype=np.float64,flags='C_CONTIGUOUS')
        dll.scores.argtypes=[ct.c_int,ct.c_int,*([dptr]*12)]
        return dll

    def _astro_at(self,c):
        # Keep the mixed slope-amplitude term in the expansion around each gas grid point.
        key=tuple(np.round((c-REF_COS)/self.cell).astype(int))
        centre=REF_COS+self.cell*np.array(key)
        if key not in self._center_cache:
            if len(self._center_cache)>=2:
                del self._center_cache[next(iter(self._center_cache))]
            name=self._cache_dir/('_'.join(map(str,key))+'.npy')
            with name.with_suffix('.lock').open('a') as lock:
                fcntl.flock(lock,fcntl.LOCK_EX)
                if not name.exists():
                    h,j=self.grid.astro(self.gas,centre,deriv=True)
                    tmp=name.with_suffix('.tmp.npy')
                    stored=np.lib.format.open_memmap(tmp,mode='w+',dtype=np.float64,shape=(7,len(h),28))
                    stored[0]=h;stored[1:]=j
                    stored.flush()
                    del stored,h,j
                    os.replace(tmp,name)
            stored=np.load(name,mmap_mode='r')
            self._center_cache[key]=(stored[0],stored[1:])
        h,j=self._center_cache[key]
        return h,j,self.delta_terms(c-centre)

    @staticmethod
    def delta_terms(d):
        return np.ascontiguousarray([*d,d[2]**2,d[2]**3,d[1]*d[2]])

    def model_weights(self,t,mode):
        if mode=='regularized':
            v=cho_solve(self.grid._regularized,self.grid.spec @ t)
            return v/v.sum()
        return self.grid.weight_solver(self.grid.spec,t,mode)

    def _ll(self,h,j,offset,w):
        gr=self.grid
        ws=w[gr.spectrum_order]
        ngrid=len(w)
        slope=np.ascontiguousarray(np.c_[np.cumsum(ws[:,::-1],axis=1)[:,::-1],np.zeros(28)])
        base=np.ascontiguousarray(np.c_[np.cumsum((ws*gr.raw_sorted)[:,::-1],axis=1)[:,::-1],np.zeros(28)])
        out=np.empty(len(h))
        self._library.scores(len(h),ngrid,h,j,offset,gr.raw_sorted,base,slope,gr.center,
                             self._stiffness, self.lw, np.array([gr.const]),out,np.zeros(1))
        return np.array([logsumexp(out[a:b]) for a,b in zip(self.splits,self.splits[1:])]).reshape(len(self.histories),self.reps)

    def evaluate(self,T,sigma8,n_eff,z_reio,methods=('distance','bounded')):
        """T is (n_model,500) or (...,500); returns logL (..., n_history,n_method,n_replicates)."""
        T=np.asarray(T); shape=T.shape[:-1]; flat=T.reshape(-1,T.shape[-1])
        if T.shape[-1]!=len(self.grid.like.k):
            raise ValueError('Sample each transfer on the official 500-point k array.')
        cs=np.column_stack([np.broadcast_to(v,shape).reshape(-1) for v in (z_reio,np.asarray(sigma8),np.asarray(n_eff))])
        if not np.all((cs[:,1] >= .5) & (cs[:,1]<=1.5) & (cs[:,2]>=-2.6) & (cs[:,2]<=-2.0)):
            raise ValueError('The input power-spectrum amplitude or slope leaves the interpolation grid.')
        cs[:,0]=np.clip(cs[:,0],7,15)/8
        cs[:,2]/=.6
        if not np.all(np.isfinite(flat)) or np.any(flat<0):
            raise ValueError('Invalid transfer amplitude')
        y=np.empty((len(cs),len(self.histories),len(methods),self.reps))
        ikeys=np.round((cs-REF_COS)/self.cell).astype(int)
        order=np.lexsort(ikeys.T)
        for i in order:
            h,j,dc=self._astro_at(cs[i])
            for k,meth in enumerate(methods):
                w=self.model_weights(flat[i],meth)
                y[i,:,k,:]=self._ll(h,j,dc,w)
        return y.reshape(*shape,len(self.histories),len(methods),self.reps)
