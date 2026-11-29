"""Bayesian marginal likelihood of the public 49-bin MIKE/HIRES Lyman-ABGD flux data."""
from . import adapter

import numpy as np
from scipy.linalg import cholesky
from scipy.spatial.distance import cdist
from scipy.special import ndtr, ndtri, logsumexp
from scipy.stats import qmc

MEAN = np.array([.364, .30, .18, .08])
PROPOSAL_CENTER = np.array([.364, .284, .155, .062])
PROPOSAL_SIGMA = np.array([.020, .019, .015, .013])
REF_COS = np.array([7.6897125244140625 / 8, .8111, -2.305 / .6])
HISTORY_NAMES = ('powerlaw','free_temperature')


def log_truncnorm(x, loc, scale, lo, hi):
    span = ndtr((hi-loc)/scale) - ndtr((lo-loc)/scale)
    return (-0.5*((x-loc)/scale)**2 - np.log(span*scale*np.sqrt(2*np.pi))).sum(axis=1)


def sample_truncnorm(u,loc,scale,lo,hi):
    l=ndtr((lo-loc)/scale)
    return loc+scale*ndtri(l+u*(ndtr((hi-loc)/scale)-l))


def logmean(x,axis=None):
    return logsumexp(x,axis=axis)-np.log(x.size if axis is None else x.shape[axis])


class ForestGrid:
    def __init__(self, grid, free_reio=False):
        self.like = l = adapter.load_likelihood(grid)
        self.free_reio = free_reio
        self.weight_solver = adapter.weights
        l.TEST_set_astro_to_fiducial = False
        self.raw = np.concatenate(l.input_full_matrix_interpolated,axis=2)[7:11,19:,:].reshape(28,-1)
        self.fid = l.PF_noPRACE[7:11,19:].flatten()
        self.hydro = np.ascontiguousarray(l.input_full_matrix_interpolated_ASTRO[7:11,19:,:].transpose(0,2,1))
        ids=np.arange(6,10)
        self.templates = [np.ascontiguousarray(l.X[:,[3,4+i,14+i,24+i]]) for i in ids]
        self.cos_templates = l.X[:,:3]
        self.gas_reio_templates=[np.ascontiguousarray(np.c_[x,self.cos_templates[:,0]]) for x in self.templates]
        self.spectrum_order = self.raw.argsort(axis=1)
        self.raw_sorted = np.take_along_axis(self.raw,self.spectrum_order,axis=1)
        expand = np.concatenate([np.eye(28),np.eye(28)[:21]])*self.fid
        observed, precision=l.y_MH_reshaped,l.cov_MH_inverted
        self.K = expand.T @ precision @ expand
        self.center = np.linalg.solve(self.K, expand.T @ precision @ observed)
        r = observed-expand @ self.center
        self.const = r @ precision @ r
        self.white=cholesky(self.K,lower=True)
        self.spec=l.Tks_grid_concat

    def gas(self, history, u):
        l=self.like
        lo,hi=l.F_prior_min[-4:],l.F_prior_max[-4:]
        x=sample_truncnorm(u[:,:4],PROPOSAL_CENTER,PROPOSAL_SIGMA,lo,hi)
        lp=log_truncnorm(x,MEAN,.04,lo,hi)
        lq=log_truncnorm(x,PROPOSAL_CENTER,PROPOSAL_SIGMA,lo,hi)
        lr=lp-lq
        redratio=(1+np.array(l.zeta_range_mh))/(1+l.zp)
        def powerlaw(slopes,uniform,a_min,a_max,bin_min,bin_max):
            scale=redratio[None,:]**slopes[:,None]
            low=np.maximum(a_min,np.max(bin_min/scale,axis=1))
            high=np.minimum(a_max,np.min(bin_max/scale,axis=1))
            width=np.maximum(high-low,0)
            amp=low+width*uniform
            return amp[:,None]*scale,width
        gamma,g_width=powerlaw(10*u[:,5]-5,u[:,6],0,2,
                               np.maximum(1,l.slope_min[-4:]),np.minimum(1.7,l.slope_max[-4:]))
        valid=g_width>0
        lr+=np.log(np.maximum(g_width,1e-100))
        if history=='powerlaw':
            t,width=powerlaw(10*u[:,7]-5,u[:,8],3000,20000,l.t0_min[-4:],l.t0_max[-4:])
            valid &= width>0
            lr+=np.log(np.maximum(width,1e-100))
        else:
            t=np.empty_like(x)
            for j in range(4):
                low=max(3000,l.t0_min[j+6])
                hi=min(20000,l.t0_max[j+6])
                if j:
                    low=np.maximum(low,t[:,j-1]-5000)
                    hi=np.minimum(hi,t[:,j-1]+5000)
                t[:,j]=low+u[:,7+j]*(hi-low)
                lr+=np.log(hi-low)
        gas=np.stack([np.broadcast_to(u[:,4,None],x.shape),
                      x/(l.F_prior_max[-4:]-l.F_prior_min[-4:]),t/(l.t0_max[-4:]-l.t0_min[-4:]),
                      gamma/(l.slope_max[-4:]-l.slope_min[-4:])],axis=-1)
        return gas[valid],lr[valid],valid

    def astro(self,gas,cos,deriv=False):
        dcos=cos-self.cos_templates
        vary_reio=gas.shape[-1]==5
        if vary_reio:
            dcos[:,0]=0.
        templates=self.gas_reio_templates if vary_reio else self.templates
        cos2=np.sum(dcos**2,axis=1)
        h=np.empty((len(gas),4,7))
        jac=np.empty((6,len(gas),4,7)) if deriv else None
        for start in range(0,len(gas),256):
            sl=slice(start,start+256)
            for z in range(4):
                d=np.sqrt(cdist(gas[sl,z],templates[z],'sqeuclidean')+cos2)
                w=(d+self.like.epsilon_astro)**-self.like.exponent_astro
                w/=w.sum(axis=1)[:,None]
                h[sl,z]=w @ self.hydro[z]
                if deriv:
                    coeff=w*(-self.like.exponent_astro/(d*(d+self.like.epsilon_astro)))
                    for k in range(3):
                        dw=coeff*dcos[:,k]
                        jac[k,sl,z]=dw @ self.hydro[z]-h[sl,z]*dw.sum(axis=1)[:,None]
                    invd2=1/d**2
                    exponent=self.like.exponent_astro
                    g1=-exponent*dcos[:,2]*invd2
                    g1s=-exponent*dcos[:,1]*invd2
                    a1=-exponent*invd2+2*exponent*dcos[:,2]**2*invd2**2
                    a2=6*exponent*dcos[:,2]*invd2**2-8*exponent*dcos[:,2]**3*invd2*invd2*invd2
                    w2=w*(g1*g1+a1)
                    w3=w*(g1*g1*g1+3*g1*a1+a2)
                    wx=w*(g1*g1s+2*exponent*dcos[:,2]*dcos[:,1]*invd2**2)
                    d1=(w*g1).sum(axis=1)[:,None]
                    d2=w2.sum(axis=1)[:,None]
                    js=jac[1,sl,z];jn=jac[2,sl,z]
                    jnn=w2 @ self.hydro[z]-d2*h[sl,z]-2*d1*jn
                    jnnn=w3 @ self.hydro[z]-w3.sum(axis=1)[:,None]*h[sl,z]-3*d2*jn-3*d1*jnn
                    jcross=wx @ self.hydro[z]-wx.sum(axis=1)[:,None]*h[sl,z]-d1*js-(w*g1s).sum(axis=1)[:,None]*jn
                    jac[3,sl,z]=jnn/2
                    jac[4,sl,z]=jnnn/6
                    jac[5,sl,z]=jcross
        return (h.reshape(-1,28),jac.reshape(6,-1,28)) if deriv else h.reshape(-1,28)

    def predicted(self,h,w):
        # For A fixed, each template is linear above the clipping knot 1-R and zero below.
        ws=w[self.spectrum_order]
        cumulative=np.c_[np.cumsum((ws*self.raw_sorted)[:,::-1],axis=1)[:,::-1],np.zeros(28)]
        counts=np.c_[np.cumsum(ws[:,::-1],axis=1)[:,::-1],np.zeros(28)]
        out=np.empty_like(h)
        for j in range(28):
            idx=np.searchsorted(self.raw_sorted[j],1.-h[:,j])
            out[:,j]=cumulative[j,idx]+counts[j,idx]*(h[:,j]-1)
        return out

    def loglike(self,h,w):
        p=self.predicted(h,w)
        residual=(p-self.center) @ self.white
        return -.5*(self.const+np.einsum('ij,ij->i',residual,residual))

def reference_curves(grid,h):
    indices=(200,199,195,193,192,100)
    return np.column_stack([grid.loglike(h,np.eye(len(grid.spec))[idx]) for idx in indices])


def log_gaussian(points,mean,chol):
    from scipy.linalg import solve_triangular
    white=solve_triangular(chol,(points-mean).T,lower=True,check_finite=False)
    return -.5*np.einsum('ij,ij->j',white,white)-np.log(chol.diagonal()).sum()


def gas_draws(grid,history,power,seed,proposal):
    if grid.free_reio:
        return free_reionization_draws(grid,history,power,seed,proposal)
    ndim=9 if history=='powerlaw' else 11
    cube=qmc.Sobol(ndim+1,scramble=True,seed=seed).random_base2(power)
    z0=ndtri(cube[:,1:ndim+1])
    lr_extra=np.zeros(len(z0))
    if proposal is None:
        z=z0
    else:
        mix,means,chols=proposal['coeff'],proposal['means'],proposal['chol']
        z=z0.copy()
        classes=np.searchsorted(np.cumsum(mix),cube[:,0])
        for i in range(1,len(mix)):
            mask=classes==i
            z[mask]=means[i]+z0[mask] @ chols[i].T
        logq=logsumexp([np.log(mix[i])+log_gaussian(z,means[i],chols[i]) for i in range(len(mix))],axis=0)
        lr_extra=log_gaussian(z,means[0],chols[0])-logq
    gas,lr,valid=grid.gas(history,np.clip(ndtr(z),1e-12,1-1e-12))
    return gas,z[valid],lr+lr_extra[valid]


def train_proposal(grid,history,out,power=16):
    rng=np.random.default_rng(5381)
    rule=None
    for it in range(2):
        gas,z,lr=gas_draws(grid,history,power,102259+it,rule)
        h=grid.astro(gas,REF_COS)
        ll=reference_curves(grid,h)*(.65 if it==0 else .85)
        ref=logsumexp(ll+lr[:,None],axis=0)
        logw=logmean(ll-ref,axis=1)+lr
        w=np.exp(logw-logsumexp(logw))
        draw=rng.choice(len(z),size=12000,replace=True,p=w)
        sample=z[draw]
        ndim=z.shape[1]
        k=8
        center=sample[rng.choice(len(sample),size=k,replace=False)].copy()
        for j in range(10):
            ix=cdist(sample,center,'sqeuclidean').argmin(axis=1)
            for i in range(k):
                if np.sum(ix==i)>ndim:
                    center[i]=sample[ix==i].mean(axis=0)
        base=np.cov(sample.T)
        chols=np.stack([np.linalg.cholesky(base+.03*np.eye(ndim)) for i in range(k)])
        coeff=np.ones(k)/k
        for j in range(18):
            prob=np.stack([np.log(coeff[i])+log_gaussian(sample,center[i],chols[i]) for i in range(k)]).T
            prob=np.exp(prob-logsumexp(prob,axis=1)[:,None]); count=prob.sum(axis=0)
            coeff=count/count.sum()
            for i in range(k):
                wi=prob[:,i]/count[i]
                center[i]=wi @ sample
                d=sample-center[i]
                cov=(wi*d.T) @ d
                chols[i]=np.linalg.cholesky(cov+.022*np.eye(ndim))
        rule=dict(means=np.vstack([np.zeros(ndim),center]),chol=np.concatenate([np.eye(ndim)[None,:,:],chols*1.16]),
                  coeff=np.r_[.05,.95*coeff])
    from .evaluate import save_npz_atomic
    save_npz_atomic(out, **rule)


def prepare_one(grid,history,power,resample,rep,out,proposal):
    seed=41473+rep
    gas,_,lr=gas_draws(grid,history,power,seed,proposal)
    h=grid.astro(gas,REF_COS)
    curves=reference_curves(grid,h)
    # Evidence normalization uses the same prior integral for every model and cancels
    # in posterior ratios. Relative normalization per replicate uses the cold anchor.
    evidences=logsumexp(curves+lr[:,None],axis=0)-power*np.log(2)
    logmix=logmean(curves-evidences,axis=1)
    pp=np.exp(lr+logmix-logsumexp(lr+logmix))
    cum=np.cumsum(pp)
    count=2**resample
    v=(np.arange(count)+np.random.default_rng(seed+1000).uniform())/count
    indices=np.searchsorted(cum,v)
    selected,counts=np.unique(indices,return_counts=True)
    from .evaluate import save_npz_atomic
    save_npz_atomic(out, gas=gas[selected], logw=-logmix[selected]+np.log(counts/count))


def free_reionization_draws(grid,history,power,seed,proposal):
    ndim=(9 if history=='powerlaw' else 11)+1
    cube=qmc.Sobol(ndim+1,scramble=True,seed=seed).random_base2(power)
    z0=ndtri(cube[:,1:])
    lr_extra=np.zeros(len(z0))
    z=z0.copy()
    if proposal is not None:
        mix,means,chols=proposal['coeff'],proposal['means'],proposal['chol']
        classes=np.searchsorted(np.cumsum(mix),cube[:,0])
        for i in range(1,len(mix)):
            select=classes==i
            z[select]=means[i]+z0[select] @ chols[i].T
        logq=logsumexp([np.log(mix[i])+log_gaussian(z,means[i],chols[i]) for i in range(len(mix))],axis=0)
        lr_extra=log_gaussian(z,means[0],chols[0])-logq
    u=np.clip(ndtr(z),1.e-12,1.-1.e-12)
    gas,lr,valid=grid.gas(history,u)
    zrei=(7.+8*u[valid,-1])/grid.like.zreio_range
    gas=np.concatenate((gas,np.broadcast_to(zrei[:,None,None],(len(gas),4,1))),axis=2)
    return gas,z[valid],lr+lr_extra[valid]
