#!/usr/bin/env python3
"""Alternative quadratures, occupation envelopes and source checks."""
import json
import numpy as np
from scipy.integrate import quad,simpson
from scipy.special import roots_legendre
from scipy.optimize import minimize_scalar
import compute_primary as p
R=p.run_grid()[0]['R']

# Direct adaptive integration of the x-integrated source on q in [0.001, 120].
def moment(j):
 def in_logq(t):
  q=np.exp(t)
  f=quad(lambda x:float(p.source_unit(q,x)),p.XR,p.XF,epsabs=2e-8,epsrel=2e-7,points=[2,4,8,16])[0]
  return q**(3+j)*f
 return quad(in_logq,np.log(.001),np.log(120),epsabs=2e-7,epsrel=2e-7,points=[-2,0,2,4])[0]
ms=[moment(j) for j in range(3)]
# Direct parent energy integral for number decay rate, no Bessel expansion.
def parent_energy_rate(x):
 # p^2 dp M/E maps to M^2 T sqrt(t^2-x^2)dt. Dimensionless source moment is nu*x^2 integral sqrt(t^2-x^2) fBE(t)dt.
 integ=quad(lambda t:np.sqrt(t*t-x*x)*np.exp(-t)/(1-np.exp(-t)),x,np.inf,epsabs=1e-11,epsrel=2e-7)[0]
 return p.NU*x*x*integ
parent_integral=quad(parent_energy_rate,1,40,epsabs=2e-7,epsrel=2e-7)[0]
# A different order for the path: integrate mean velocity in log a, no asinh kernel.
q=np.geomspace(.001,100,1601); f=p.spectrum_unit(q,96); lq=np.log(q); weight=q**3*f;norm=simpson(weight,x=lq)
def ensemble_path(na):
 a=np.geomspace(p.AF,1,na)
 speed=simpson(weight[None,:]*(q*p.RPERQ)[None,:]/np.hypot(a[:,None],(q*p.RPERQ)[None,:]),x=lq,axis=1)/norm
 # Direct background evaluation, bypass original LOG_TOTAL spline.
 integrand=speed*a*p.ref.C/(100*p.ref.H)/np.sqrt(p.ref.scaled_total(a))
 return simpson(integrand,x=np.log(a))
paths={str(n):float(ensemble_path(n)) for n in [801,1601,3201]}
# Global occupation envelope: on every q bin, bound 1/q^2 by its left endpoint,
# and minimize u=q+x^2/(4q) over that bin exactly. Adaptive error is added positively.
def bin_bound(lo,hi):
 def integrand(x):
  qmin=np.clip(x/2,lo,hi)
  u=qmin+x*x/(4*qmin)
  return p.NU*x*x/lo**2*(-np.log1p(-np.exp(-u)))
 value,error=quad(integrand,p.XR,p.XF,epsabs=1e-10,epsrel=1e-7,points=[x for x in [2*lo,2*hi] if p.XR<x<p.XF])
 return R*(value+error)
qbins=np.geomspace(.01,40,601)
bounds=[bin_bound(lo,hi) for lo,hi in zip(qbins[:-1],qbins[1:])]
# Below .01: f <= nu R (XF-XR) XF^2/q^2 exp[-1/(4q)]/(1-exp[-1/(4q)]).
# This bound increases for q<1/8, so its value at .01 bounds that entire region.
qlow=qbins[0]
low_bound=p.NU*R*(p.XF-p.XR)*p.XF**2/qlow**2*np.exp(-1/(4*qlow))/(1-np.exp(-1/(4*qlow)))
qhigh=qbins[-1]
high_bound=p.NU*R*(p.XF**3-p.XR**3)/(3*qhigh**2)*np.exp(-qhigh)/(1-np.exp(-qhigh))
global_f_bound=max(max(bounds),low_bound,high_bound)
# f(q) exp(q), evaluated stably, controls inverse/gain via detailed balance.
xs,ws=p.gauss_interval(128,1,40)
def expq_f(q):
 u=q+xs**2/(4*q); rat=np.ones_like(u); use=u<35
 rat[use]=-np.log1p(-np.exp(-u[use]))/np.exp(-u[use])
 return R*np.dot(ws,p.NU*xs**2/q**2*np.exp(-xs**2/(4*q))*rat)
peak=minimize_scalar(lambda t:-expq_f(np.exp(t)),bounds=(-5,8),method='bounded')
# Certified coarse envelope for f exp(q): e^q L(u)<=e^-x²/(4q)/(1-e^-u).
# Across [lo,hi], denominator >=1-exp(-min u), exponent <=exp(-x²/(4hi)).
def inverse_bin(lo,hi):
 def fun(x):
  qm=np.clip(x/2,lo,hi); u=qm+x*x/(4*qm)
  return p.NU*x*x/lo**2*np.exp(-x*x/(4*hi))/(1-np.exp(-u))
 val,err=quad(fun,1,40,epsabs=1e-9,epsrel=1e-7)
 return R*(val+err)
ibins=np.geomspace(.01,10000,1001)
inverse_envelope=max(inverse_bin(lo,hi) for lo,hi in zip(ibins[:-1],ibins[1:]))
inverse_envelope=max(inverse_envelope,low_bound*np.exp(.01),p.NU*R*(p.XF**3-p.XR**3)/(3*10000**2))
# Stable small solution A=(1+A*a)^2 of the gain-only supersolution bound.
a=global_f_bound
amp=2/(1-2*a+np.sqrt(1-4*a))
# Coefficient a is <1/4, so the monotone gain-only Volterra system admits A*f0 supersolution.
# Direct nonlinear inverse loss is bounded relative to forward gain by (A sup f0 e^q)^2.
inverse_relative=(amp*inverse_envelope)**2
# Production time table uses independent parent-energy integral points for spot checks.
rate_spots={str(x):{'energy':parent_energy_rate(x),'bessel':p.source_number_dx(x)} for x in [1,2,4,8,16,30,40]}
# Old benchmark anchor recomputed independently through explicit spectrum table and scalar path.
qa=np.geomspace(1e-5,120,1601)
fanchor=sum(fr*sc**(-2.5)*qa**(-.5)*np.exp(-qa/sc) for fr,sc in p.ref.weights_scales(.65))
wa=qa**3*fanchor;loga=np.log(qa)
anchor_mom=[simpson(wa*qa**j,x=loga)/simpson(wa,x=loga) for j in [1,2]]
# Use the original reference kernel; this anchor is an adapter test only, not independent kernel validation.
anchor_distance=simpson(wa*np.array([p.ref.kernel(v*p.ref.MU/2.5) for v in qa]),x=loga)/simpson(wa,x=loga)
anchor_expected=p.ref.mean_distance(.65)
# Negative controls detect occupation/number and missing log-Jacobian mistakes.
wrong_g_moment=simpson(qa**5*fanchor*qa,x=loga)/simpson(qa**5*fanchor,x=loga)
wrong_jacobian=simpson(qa**2*fanchor*qa,x=loga)/simpson(qa**2*fanchor,x=loga)
# Explicit background resolution checks; no frozen cache substitution.
def background_path(neutrino_order,table_nodes):
 from scipy.special import roots_laguerre
 from scipy.interpolate import CubicSpline
 nq,nw=roots_laguerre(neutrino_order)
 nw=nw*nq**2/(1+np.exp(-nq))/(7*np.pi**4/120)
 def neutrino(a):return p.ref.ONU_REL*(np.hypot(np.asarray(a)[...,None]*p.ref.NU_M_OVER_T,nq)@nw)
 ol=1-(p.ref.OG+p.ref.OUR+float(neutrino(1))+p.ref.OBC)
 def total(a):return p.ref.OG+p.ref.OUR+neutrino(a)+p.ref.OBC*np.asarray(a)+ol*np.asarray(a)**4
 logs=np.linspace(np.log(1e-15),0,table_nodes)
 spline=CubicSpline(logs,np.log(total(np.exp(logs))))
 z,w=roots_legendre(128);r=q*p.RPERQ;lo=np.arcsinh(p.AF/r);hi=np.arcsinh(1/r)
 t=lo[:,None]+(z+1)*(hi-lo)[:,None]/2; aa=r[:,None]*np.sinh(t)
 inv=np.exp(-.5*spline(np.log(np.maximum(aa,1e-15))))
 vals=p.ref.C/(100*p.ref.H)*r*(hi-lo)/2*(inv@w)
 return simpson(weight*vals,x=lq)/norm
bgladder=[{'neutrino_order':n,'table_nodes':nt,'distance_Mpc':float(background_path(n,nt))} for n,nt in [(48,3201),(192,3201),(96,1601),(96,6401)]]
results=dict(
 direct_adaptive_source_moments_per_R=ms,direct_parent_energy_integral=parent_integral,
 mean_q=ms[1]/ms[0],mean_q2=ms[2]/ms[0],ensemble_velocity_paths_Mpc=paths,
 uniform_f_bound=float(global_f_bound),f_bound_components={'interior':max(bounds),'low':low_bound,'high':high_bound},
 bosonic_gain_supersolution_amplification=float(amp),bosonic_gain_relative_upper=float(amp-1),
 expq_f_peak=float(-peak.fun),expq_f_peak_q=float(np.exp(peak.x)),expq_f_uniform_envelope=float(inverse_envelope),
 inverse_loss_relative_to_gain_upper=float(inverse_relative),parent_rate_spot_checks=rate_spots,
 background_resolution_ladder=bgladder,
 anchor=dict(mean_q=anchor_mom[0],mean_q2=anchor_mom[1],distance_Mpc=anchor_distance,expected_distance_Mpc=anchor_expected),
 negative_controls=dict(exported_g_as_f_mean_q=wrong_g_moment,missing_log_jacobian_mean_q=wrong_jacobian,correct_mean_q=2.5))
(p.RES/'validation.json').write_text(json.dumps(results,indent=2)+'\n')
print(json.dumps(results,indent=2),flush=True)
