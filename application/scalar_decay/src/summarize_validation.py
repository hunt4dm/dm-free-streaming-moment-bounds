#!/usr/bin/env python3
import json
import numpy as np
from scipy.integrate import simpson
import compute_primary as p
r=json.loads((p.RES/'primary_results.json').read_text());v=json.loads((p.RES/'validation.json').read_text());b=r['baseline'];ph=r['physical']
keys=['integral_q2_f_per_R','R','mean_q','mean_q2','B','distance_Mpc']
ladder={key:max(abs(row[key]/b[key]-1) for row in r['convergence_ladder']) for key in keys}
q,f,g=np.loadtxt(p.RES/'absolute_psd.csv',delimiter=',',skiprows=1).T
lq=np.log(q);norm=simpson(q**3*f,x=lq)
raw_yield=45/(4*np.pi**4*p.G)*norm
ret=dict(
 required_numerical_relative_accuracy=1e-4,max_relative_resolution_shifts=ladder,
 independent_form_relative_differences={
  'moment_integral_adaptive':abs(v['direct_adaptive_source_moments_per_R'][0]/b['integral_q2_f_per_R']-1),
  'parent_energy_integral':abs(v['direct_parent_energy_integral']/b['integral_q2_f_per_R']-1),
  'mean_q_adaptive':abs(v['mean_q']/b['mean_q']-1),
  'mean_q2_adaptive':abs(v['mean_q2']/b['mean_q2']-1),
  'ensemble_path':abs(v['ensemble_velocity_paths_Mpc']['1601']/b['distance_Mpc']-1)},
 max_background_resolution_shift=max(abs(a['distance_Mpc']/b['distance_Mpc']-1) for a in v['background_resolution_ladder']),
 exported_psd=dict(integral_g_dq=float(simpson(q*g,x=lq)),number_density_per_cm3=float(p.N_PREFACTOR*norm*1e-6),yield_number=float(raw_yield),omega_from_source=float(p.N_PREFACTOR*norm*p.MJ*p.GEV_J/p.ref.C_SI**2/p.ref.RHO_CRIT*p.ref.H**2)),
 preconditions=dict(uniform_leading_f_upper=v['uniform_f_bound'],uniform_full_gain_f_upper=v['bosonic_gain_supersolution_amplification']*v['uniform_f_bound'],
  normalized_positive_observable_relative_statistics_bound=v['bosonic_gain_supersolution_amplification']/(1-v['inverse_loss_relative_to_gain_upper'])-1,
  present_kinetic_density_fraction_upper=.5*p.RPERQ**2*b['mean_q2'],mass_ratio=p.MJ/p.M,
  parent_radiation_fraction_upper=1/p.G,expansion_H_fraction_bound=np.sqrt(1+1/p.G)-1,
  note='Uniform final-state bounds condition on the prescribed equilibrium parent and unchanged source background; they do not certify an unspecified thermalizing bath interaction.'),
 numerical_error_budget_relative=[{'source':'source integration and exported representation','conservative_allowance':1e-7},{'source':'path/background quadrature and representation','conservative_allowance':1e-7},{'source':'abundance SI/natural-unit arithmetic within stated constant convention','conservative_allowance':1e-10}],
 total_numerical_relative_allowance=2.001e-7,
 physical_accuracy_note='Leading rare-decay result. Numerical target is met; ~0.62% conservative final-state correction is a separate physical approximation. Constant g*, vacuum masses, prescribed equilibrium and postproduction reference expansion remain explicit model assumptions. No full-model percent-accuracy certificate is claimed.')

assert max(ladder.values())<1e-4
assert max(ret['independent_form_relative_differences'].values())<1e-4
assert abs(ret['exported_psd']['omega_from_source']/p.OMEGA-1)<1e-10
assert ph['lower_Mpc']<b['distance_Mpc']<ph['upper_Mpc']
assert ph['tangency_residual_at_zero']>0
assert v['uniform_f_bound']<.01
(p.RES/'validation_summary.json').write_text(json.dumps(ret,indent=2)+'\n')
print(json.dumps(ret,indent=2))
