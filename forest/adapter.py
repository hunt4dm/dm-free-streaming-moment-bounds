"""Compute MIKE/HIRES flux and conditional likelihood with public MontePython 3.6 grids."""
import ast
import importlib.util
from pathlib import Path
import pickle
import sys
from types import ModuleType, SimpleNamespace

import numpy as np
from scipy.optimize import lsq_linear


class ArrayUnpickler(pickle.Unpickler):
    def find_class(self, module, name):
        whitelist={('numpy','dtype'):np.dtype,('numpy','ndarray'):np.ndarray,
                   ('numpy.core.multiarray','_reconstruct'):np._core.multiarray._reconstruct}
        if (module,name) not in whitelist:
            raise ValueError(f"Unknown pickle global {module}.{name}")
        return whitelist[module,name]

def array(path):
    with open(path,'rb') as f:
        result=ArrayUnpickler(f,encoding='bytes').load()
    if not isinstance(result,np.ndarray) or result.dtype.kind not in 'if': raise ValueError(path)
    return result

def load_likelihood(here):
    stub=ModuleType('montepython.likelihood_class')
    class Config:
        def __init__(self,path,data,command_line):
            for line in (here/'abgd_settings.data').read_text().splitlines():
                if line.startswith('Lya_abgd.'):
                    name,s=line.removeprefix('Lya_abgd.').split('=',1)
                    val=here if name.strip()=='data_directory' else ast.literal_eval(s.strip())
                    setattr(self,name.strip(),val)
        def need_cosmo_arguments(self,*args): pass
    stub.Likelihood=Config
    sys.modules['montepython.likelihood_class']=stub
    exceptions=ModuleType('io_mp')
    exceptions.ConfigurationError=ValueError
    exceptions.LikelihoodError=ValueError
    sys.modules['io_mp']=exceptions
    spec=importlib.util.spec_from_file_location('abgd_official',here/'abgd_reference.py')
    mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
    descriptor=mod.Lya_abgd
    descriptor.loadpickle=staticmethod(array)
    d=SimpleNamespace(get_mcmc_parameters=lambda tag:['sigma8','z_reio'] if tag==['derived'] else [])
    return descriptor(None,d,SimpleNamespace(folder=here))

def weights(grid,t,method):
    diff=np.linalg.norm(grid-t,axis=1)
    if method=='distance':
        w=1/(diff+1e-8)**6
    elif method=='bounded':
        w=lsq_linear(grid.T,t,bounds=(0,1)).x
    else:
        raise ValueError(f'Unknown interpolation method: {method}')
    return w/w.sum()
