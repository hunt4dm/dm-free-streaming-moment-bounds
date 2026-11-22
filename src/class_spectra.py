"""Linear z=0 total-matter spectra for matched-moment collisionless relics."""
import argparse
import json
import os
from pathlib import Path
from time import monotonic
import numpy as np
from scipy.optimize import brentq
from scipy.interpolate import PchipInterpolator
from model import ROOT, spectrum_components, H, OMB, OMDM, TCMB, T_RATIO, MASS, N_UR, T_NU, M_NU, AS, NS, TAU, YHE

def generate_psd(w):
    q = np.geomspace(1e-6, 165., 1400)
    # q is p/T_* in CLASS, and has mean 2.5. The common normalization
    # cancels because both the mass and the present density are supplied.
    phase = sum(p * scale**(-2.5) * q**(-.5) * np.exp(-q/scale)
                for p, scale in spectrum_components(w))
    filename = 'psd_matched.dat' if w == 'matched' else f'psd_w{float(w):.2f}.dat'
    path = ROOT/'results'/filename
    tmp=path.with_suffix(f'.{os.getpid()}.tmp')
    np.savetxt(tmp, np.column_stack([q,phase]), fmt='%.14e')
    tmp.replace(path)
    return path

def run_case(label, precision, k):
    # The same massive standard neutrino appears in the CDM, summed, and split runs.
    # CLASS requires positive CDM to define synchronous gauge. Its precision
    # floor is Omega_cdm=1e-10 by default. Include this amount in the budget.
    floor_omega = 1e-10*H**2
    multipoles = 24 if precision=='base' else 40
    tolerance = 2e-4 if precision=='base' else 4e-5
    params = dict(h=H, omega_b=OMB, omega_cdm=OMDM, T_cmb=TCMB, N_ur=N_UR,
                  A_s=AS, n_s=NS, tau_reio=TAU, YHe=YHE, gauge='synchronous',
                  N_ncdm=1, m_ncdm=str(M_NU), T_ncdm=str(T_NU),
                  output='mPk', z_max_pk=0., **{'P_k_max_h/Mpc':1.06*k[-1]},
                  ncdm_fluid_approximation=3,
                  l_max_ncdm=multipoles, tol_ncdm_synchronous=tolerance, tol_ncdm_bg=1e-7)
    if label!='cdm':
        path=generate_psd(label)
        params.update(omega_cdm=floor_omega,N_ncdm=2,omega_ncdm=f'0,{OMDM-floor_omega}',
                      m_ncdm=f'{M_NU},{MASS}',T_ncdm=f'{T_NU},{T_RATIO}',
                      use_ncdm_psd_files='0,1',ncdm_psd_filenames=str(path))
    if precision=='split' and label!='cdm':
        mix=spectrum_components(label)
        # The temperatures rescale the two distributions. Present mass fractions
        # equal number fractions to the sub-1e-13 kinetic correction for these keV models.
        path=ROOT/'results'/f'unit_gamma_{label}.dat'
        q=np.geomspace(1e-6,100.,1400)
        np.savetxt(path,np.column_stack([q,q**(-.5)*np.exp(-q)]))
        params.update(N_ncdm=1+len(mix),omega_ncdm=','.join(['0']+[str((OMDM-floor_omega)*p) for p,_ in mix]),
                      m_ncdm=','.join([str(M_NU)]+[str(MASS)]*len(mix)),
                      T_ncdm=','.join([str(T_NU)]+[str(T_RATIO*s) for _,s in mix]),
                      use_ncdm_psd_files=','.join(['0']+['1']*len(mix)),
                      ncdm_psd_filenames=','.join([str(path)]*len(mix)))
    if precision in ('fine','split'):
        params.update(k_per_decade_for_pk=40, tol_perturbations_integration=3e-6)
    else:
        params.update(k_per_decade_for_pk=22)
    from classy import Class
    c=Class()
    c.set(params)
    try:
        c.compute()
        pk=np.array([c.pk_lin(float(ki*H),0)*H**3 for ki in k])
        bg=c.get_background()
        derived=c.get_current_derived_parameters(['z_eq','age','Omega_m','Neff','YHe'])
        derived['h']=float(c.h())
        derived['Omega_cdm']=float(c.Omega0_cdm())
        derived['Omega_g']=float(c.Omega_g())
        par_record=dict(params)
        if 'ncdm_psd_filenames' in par_record:
            par_record['ncdm_psd_filenames']=','.join(Path(f).name for f in par_record['ncdm_psd_filenames'].split(','))
        (ROOT/'results'/f'parameters_{label}_{precision}.json').write_text(
            json.dumps({'input':par_record,'derived':derived}, indent=2)+'\n')
        keys=['z','H [1/Mpc]']
        np.savetxt(ROOT/'results'/f'bg_{label}_{precision}.csv',
                   np.column_stack([bg[key] for key in keys]),delimiter=',',
                   header='z,H_over_c_per_Mpc',comments='')
        return pk
    finally:
        c.struct_cleanup()
        c.empty()

def crossing(k,ratio):
    """First resolved downward crossing of half the CDM power."""
    brackets=np.flatnonzero((ratio[:-1]>.5)&(ratio[1:]<=.5))
    if not len(brackets):
        raise ValueError("No downward half-power crossing in the sampled wavenumber range")
    j=brackets[0]
    interp=PchipInterpolator(np.log(k),ratio)
    return float(np.exp(brentq(lambda x:interp(x)-.5,np.log(k[j]),np.log(k[j+1]))))

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--precision',choices=['base','fine','split'],required=True)
    parser.add_argument('--labels',nargs='+',default=['cdm','0.40','0.65','0.90'])
    args=parser.parse_args()
    k=np.geomspace(.03,85,190)
    for label in args.labels:
        start=monotonic()
        pk=run_case(label,args.precision,k)
        assert np.all(np.isfinite(pk)) and np.all(pk>0)
        np.savetxt(ROOT/'results'/f'pk_{label}_{args.precision}.csv',np.column_stack([k,pk]),
                   header='k_h_per_Mpc,P_total_Mpc_over_h_cubed',delimiter=',',comments='')
        print(label,args.precision,'seconds',round(monotonic()-start,1),flush=True)
