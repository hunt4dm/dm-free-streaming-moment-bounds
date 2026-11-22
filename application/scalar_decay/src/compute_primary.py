#!/usr/bin/env python3
"""Primary finite-window BE-decay example, direct integration of the collision source.
The physical abundance fixes the partial width without CLASS rescaling.
"""
from pathlib import Path
import sys, json, time
import numpy as np
from scipy.integrate import simpson, quad
from scipy.special import roots_legendre, kv
from scipy.optimize import minimize_scalar, brentq
PROJECT=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(PROJECT/'src'))
import model as ref
ROOT=Path(__file__).resolve().parents[1]
RES=ROOT/'results'; RES.mkdir(exist_ok=True)
G=106.75; GS0=3.91; M=1.e4; MJ=1.e-4; XR=1.; XF=40.; NU=2.; OMEGA=.1200
HBAR=ref.H_PLANCK_SI/(2*np.pi)
GEV_J=1.e9*ref.EV_SI
MPL=np.sqrt(HBAR*ref.C_SI/ref.G_SI)*ref.C_SI**2/GEV_J
M0=MPL/np.sqrt(4*np.pi**3*G/45)
TSTAR_EV=(GS0/G)**(1/3)*ref.KB*ref.TCMB
RPERQ=TSTAR_EV/(MJ*1.e9)
AF=XF*TSTAR_EV/(M*1.e9)
AR=XR*TSTAR_EV/(M*1.e9)
N_TARGET=OMEGA/ref.H**2*ref.RHO_CRIT/(MJ*GEV_J/ref.C_SI**2)
N_PREFACTOR=(TSTAR_EV*ref.EV_SI/(HBAR*ref.C_SI))**3/(2*np.pi**2)
S0=(2*np.pi**2/45)*GS0*(ref.KB_SI*ref.TCMB/(HBAR*ref.C_SI))**3


def gauss_interval(n,lo,hi):
    z,w=roots_legendre(n)
    return lo+(z+1)*(hi-lo)/2,w*(hi-lo)/2


def source_unit(q,x):
    """df/dx divided by R=Gamma M0/M^2, one J state and two daughters/decay."""
    q=np.asarray(q); x=np.asarray(x)
    u=q+x*x/(4*q)
    return NU*x*x/q**2*(-np.log1p(-np.exp(-u)))


def spectrum_unit(q,nx=96,xf=XF):
    xs,ws=gauss_interval(nx,XR,xf)
    q=np.atleast_1d(q)
    return source_unit(q[:,None],xs[None,:])@ws


def paths(q,na=128,start=AF):
    """Vectorized asinh quadrature using the prescribed project's Planck background."""
    r=np.asarray(q)*RPERQ
    z,w=roots_legendre(na)
    lo=np.arcsinh(start/r); hi=np.arcsinh(1/r)
    t=lo[:,None]+(z+1)[None,:]*(hi-lo)[:,None]/2
    a=r[:,None]*np.sinh(t)
    return ref.C/(100*ref.H)*r*(hi-lo)/2*(ref.inverse_root_total(a)@w)


def run_grid(nq=1601,nx=96,qmin=1e-4,qmax=80.,na=128,xf=XF):
    q=np.geomspace(qmin,qmax,nq); f1=spectrum_unit(q,nx,xf)
    weights=q**3*f1; lq=np.log(q)
    mj=np.array([simpson(weights*q**j,x=lq) for j in range(4)])
    R=N_TARGET/(N_PREFACTOR*mj[0])
    mean=mj[1]/mj[0]; second=mj[2]/mj[0]
    lam=simpson(weights*paths(q,na,start=xf*TSTAR_EV/(M*1e9)),x=lq)/mj[0]
    out=dict(nq=nq,nx=nx,qmin=qmin,qmax=qmax,na=na,xf=xf,
      integral_q2_f_per_R=float(mj[0]),R=float(R),mean_q=float(mean),mean_q2=float(second),
      mean_q3=float(mj[3]/mj[0]),B=float(second/mean**2),mean_r=float(mean*RPERQ),
      distance_Mpc=float(lam),yield_per_R=float(45/(4*np.pi**4*G)*mj[0]))
    return out,q,f1*R


def source_number_dx(x):
    # Independently integrated parent number decay rate; BE expansion by k.
    k=np.arange(1,101,dtype=float)
    return float(NU*x**3*np.sum(kv(1,k*x)/k))


def properties(out):
    R=out['R']; gamma=R*M*M/M0; mu=np.sqrt(8*np.pi*M*gamma)
    peak=minimize_scalar(lambda lq:-float(spectrum_unit([np.exp(lq)],128)[0]),
                         bounds=(np.log(.002),np.log(30.)),method='bounded',options={'xatol':1e-11})
    qpeak=np.exp(peak.x); fmax=-peak.fun*R
    source_integral=quad(source_number_dx,XR,XF,epsabs=1e-9,epsrel=2e-7)[0]
    quantiles={str(p):float(brentq(lambda x:quad(source_number_dx,XR,x,epsabs=1e-9,epsrel=2e-7)[0]/source_integral-p,XR,XF)) for p in (.01,.1,.5,.9,.99,.999)}
    tail=quad(source_number_dx,XF,np.inf,epsabs=1e-18,epsrel=1e-5)[0]
    mean_r=out['mean_r']; B=out['B']; y=B*mean_r
    lower=ref.kernel(y,start=AF)/B; upper=ref.kernel(mean_r,start=AF)
    # K'(r)=int W(a)*a^2/(a^2+r^2)^(3/2) da. Log-a form is stable at r=0.
    kprime0=ref.C/(100*ref.H)*quad(lambda z:float(ref.inverse_root_total(np.exp(z))),np.log(AF),0,epsabs=1e-7,epsrel=2e-7)[0]
    kprimey=ref.C/(100*ref.H)*quad(lambda z:float(ref.inverse_root_total(np.exp(z)))/(1+(y/np.exp(z))**2)**1.5,np.log(AF),0,epsabs=1e-7,epsrel=2e-7)[0]
    tangency=kprime0+kprimey-2*ref.kernel(y,start=AF)/y
    omitted_bound=ref.C/(100*ref.H)/np.sqrt(float(ref.scaled_total(0.)))*(AF-AR)
    def objective(z):
      yy=1+(B-1)/(1-z); hot=(1-z)/(yy-z)
      return (1-hot)*ref.kernel(z*mean_r,start=AF)+hot*ref.kernel(yy*mean_r,start=AF)
    zs=np.r_[0.,np.geomspace(1e-10,.1,70),np.linspace(.1,.999,151)]
    objectives=np.array([objective(z) for z in zs])
    return dict(width_GeV=float(gamma),coupling_mu_GeV=float(mu),coupling_mu_over_M=float(mu/M),
      Gamma_over_H_at_M=float(R),Gamma_over_H_at_xf=float(R*XF**2),
      q_of_fmax=float(qpeak),fmax=float(fmax),max_stimulation_factor_minus_one=float((1+fmax)**2-1),
      number_density_per_cm3=float(N_TARGET*1e-6),yield_number=float(N_TARGET/S0),
      source_q2_integral_per_R=float(source_integral),source_vs_spectrum_relative=float(source_integral/out['integral_q2_f_per_R']-1),
      number_production_quantiles_x=quantiles,
      Gamma_over_H_at_number_quantiles={p:float(R*x*x) for p,x in quantiles.items()},
      omitted_x_gt_40_number_fraction=float(tail/source_integral),
      lower_Mpc=float(lower),upper_Mpc=float(upper),minimum_lower_node_r=0.,minimum_upper_node_r=float(y),
      minimum_hot_number_fraction=float(1/B),tangency_residual_at_zero=float(tangency),
      objective_grid_min_z=float(zs[np.argmin(objectives)]),objective_grid_min_Mpc=float(min(objectives)),
      postproduction_interval_position=float((out['distance_Mpc']-lower)/(upper-lower)),
      birth_path_minus_postproduction_upper_bound_Mpc=float(omitted_bound),
      bound_relative_to_postproduction=float(omitted_bound/out['distance_Mpc']))


def main():
    start=time.monotonic(); out,q,f=run_grid(); extra=properties(out)
    inputs=dict(parent_mass_GeV=M,daughter_mass_GeV=MJ,x_start=XR,x_end=XF,g_rho=G,g_s=G,g_s0=GS0,
      daughters_per_decay=NU,parent_states=1,daughter_states=1,omega_target=OMEGA,temperature_gamma_K=ref.TCMB,
      Tstar0_eV=float(TSTAR_EV),Planck_mass_GeV=float(MPL),M0_GeV=float(M0),a_start=float(AR),a_end=float(AF),r_per_q=float(RPERQ))
    output=dict(inputs=inputs,baseline=out,physical=extra)
    np.savetxt(RES/'absolute_psd.csv',np.column_stack([q,f,q*q*f/simpson(q**3*f,x=np.log(q))]),delimiter=',',header='q,f_per_state,g_number_density',comments='')
    print(json.dumps({'baseline':out,'physical':extra,'seconds':time.monotonic()-start},indent=2),flush=True)
    ladder=[]
    configs=[dict(nq=n) for n in [801,3201]]+[dict(nx=n) for n in [48,192]]+[dict(qmin=v) for v in [1e-3,1e-5]]+[dict(qmax=v) for v in [40.,120.]]+[dict(na=n) for n in [64,256]]
    for config in configs:
      result,_,_=run_grid(**config); result['varied']=config; ladder.append(result)
      print('ladder',config,result['mean_q'],result['distance_Mpc'],flush=True)
    tail_results=[]
    for xf in [30.,50.]:
      result,_,_=run_grid(xf=xf); tail_results.append(result)
    output.update(convergence_ladder=ladder,production_window_checks=tail_results)
    # Production history, not a second normalization choice: integrate the number source
    # and use the width obtained from the absolute final physical density above.
    xhist=np.unique(np.r_[np.geomspace(XR,XF,161),list(extra['number_production_quantiles_x'].values())])
    history=[]
    total_source=extra['source_q2_integral_per_R']
    for x in xhist:
      fraction=quad(source_number_dx,XR,float(x),epsabs=1e-8,epsrel=2e-7)[0]/total_source
      history.append([x,M/x,x*TSTAR_EV/(M*1e9),source_number_dx(x)/total_source,fraction,out['R']*x*x])
    np.savetxt(RES/'production_history.csv',history,delimiter=',',header='x,T_GeV,a,d_number_fraction_dx,cumulative_number_fraction,Gamma_over_H',comments='')
    (RES/'primary_results.json').write_text(json.dumps(output,indent=2)+'\n')

if __name__=='__main__': main()
