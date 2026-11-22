"""Reconstruct the equal-distance comparison from individual CLASS spectra."""
import json
import numpy as np
from scipy.special import gamma, gammainc
from scipy.optimize import brentq
from analyze import integrated_path, load_pk
from model import (ROOT, MU, OMDM, H, RHO_CRIT, MASS, C_SI, EV_SI, H_PLANCK_SI,
                   KB_SI, TCMB, T_RATIO, AEQ, path_matching_fraction,
                   spectrum_components, mean_distance)
from class_spectra import crossing


def occupancy(components):
    """Pauli diagnostic for a two-state fermion occupying the relic density."""
    omega_relic = OMDM/H**2 - 1e-10
    density = omega_relic * RHO_CRIT / (MASS*EV_SI/C_SI**2)
    momentum_unit = KB_SI*TCMB*T_RATIO / C_SI
    hbar = H_PLANCK_SI / (2*np.pi)
    prefactor = 2*np.pi**2 * density * (hbar/momentum_unit)**3 / 2

    def per_state(q):
        return prefactor * q**(-0.5) / gamma(2.5) * sum(
            weight * scale**(-2.5) * np.exp(-q/scale) for weight,scale in components)

    threshold = brentq(lambda q: per_state(q)-1., 1e-16, 10.)
    fraction = sum(p * gammainc(2.5,threshold/s) for p,s in components)
    return dict(number_density_per_cm3=float(density*1e-6),
                threshold_q=float(threshold), number_fraction_in_region=float(fraction))


def half_power_comparison(precision):
    k, cold = load_pk('cdm',precision)
    ka, a = load_pk('matched',precision)
    kb, b = load_pk('0.65',precision)
    assert np.array_equal(k,ka) and np.array_equal(k,kb)
    assert all(abs(p[0]/cold[0]-1)<.002 for p in (a,b))
    assert all(np.count_nonzero((p[:-1]/cold[:-1]>.5)&(p[1:]/cold[1:]<=.5))==1 for p in (a,b))
    ha = crossing(k,a/cold)
    hb = crossing(k,b/cold)
    # Largest magnitude on the original 190-point reporting grid.
    percent_difference = 100 * (a/b - 1)
    peak = np.argmax(np.abs(percent_difference))
    return dict(matched_k_half_h_Mpc=ha,reference_k_half_h_Mpc=hb,
                largest_difference_grid_k_h_Mpc=float(k[peak]),
                signed_percent_at_largest_grid_difference=float(percent_difference[peak]),
                k_half_percent_vs_reference=100*(ha/hb-1),
                P_percent_vs_reference_at_k85=100*(a[-1]/b[-1]-1),
                P_matched_over_cdm_at_k85=a[-1]/cold[-1],
                P_reference_over_cdm_at_k85=b[-1]/cold[-1])


def main():
    eta = path_matching_fraction()
    assert all(abs(path_matching_fraction(n) - eta)<2e-10 for n in (64, 256))
    today = eta*mean_distance(.40)+(1-eta)*mean_distance(.90)
    equality = eta*mean_distance(.40,AEQ)+(1-eta)*mean_distance(.90,AEQ)
    target = mean_distance(.65)
    assert abs(today-target)<1e-14
    direct, live, moments = integrated_path('matched')
    other_direct, other_live, _ = integrated_path('0.65')
    assert np.allclose(moments[:2], [2.5,13.125], rtol=2e-9)
    assert abs(direct-today)<1e-9 and abs(other_direct-target)<1e-9
    differences = []
    for precision in ('base','fine'):
        k, matched = load_pk('matched',precision)
        _, reference = load_pk('0.65',precision)
        differences.append(100*(matched/reference - 1))
    shifts = np.abs(differences[0] - differences[1])
    maximum = int(np.argmax(shifts))
    scale_factors = np.geomspace(1e-14, 1., 4000)
    expansion = []
    for label in ('matched', '0.65'):
        redshift, hc = np.loadtxt(ROOT/'results'/f'bg_{label}_fine.csv',
                                 delimiter=',', skiprows=1).T
        order = np.argsort(redshift)
        assert np.log1p(redshift.max()) >= -np.log(scale_factors[0])-1e-8
        expansion.append(np.exp(np.interp(-np.log(scale_factors),
                           np.log1p(redshift[order]), np.log(hc[order]))))
    max_expansion_difference = np.max(np.abs(expansion[0]/expansion[1]-1))
    out = dict(max_resolution_shift_percentage_points=float(shifts[maximum]),
               max_relative_H_difference=float(max_expansion_difference),
               H_comparison_scale_factor_range=[float(scale_factors[0]), float(scale_factors[-1])],
               k_of_max_resolution_shift_h_Mpc=float(k[maximum]), eta=float(eta), mu=MU, raw_moments_from_occupation=moments,
               equality_epoch_Mpc=float(equality), shared_today_Mpc=float(today),
               reference_selfconsistent_Mpc=other_live, matched_selfconsistent_Mpc=live,
               own_background_difference_Mpc=float(live-other_live),
               tabulated_fixed_background_difference_Mpc=float(direct-other_direct),
               precision={p:half_power_comparison(p) for p in ('base','fine')},
               two_state_fermion={label:occupancy(spectrum_components(label))
                                  for label in ('0.40','0.65','0.90','matched')})
    (ROOT/'results'/'matched_path.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out,indent=2))


if __name__ == '__main__':
    main()
