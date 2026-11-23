"""Generate and compare scalar-decay and matched-CDM spectra using CLASS 3.4.3."""
import argparse
import hashlib
import json
import os
from importlib.metadata import version
from pathlib import Path

import numpy as np
from classy import Class, __version__
from scipy.integrate import simpson
from scipy.interpolate import PchipInterpolator
from scipy.optimize import brentq

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'results'
H = 0.6736
K = np.geomspace(0.03, 600.0, 401)
MODEL_NAMES = ('scalar', 'cdm')
TIERS = ('base', 'fine')
EPOCHS = (0, 20)
SCALAR_TEMPERATURE_RATIO = (3.91 / 106.75) ** (1 / 3)


def write_json(path, record):
    path.write_text(json.dumps(record, indent=2, allow_nan=False) + '\n')


def prepare():
    source = OUT / 'absolute_psd.csv'
    q, occupation, number_law = np.loadtxt(source, delimiter=',', skiprows=1).T
    assert np.all(np.diff(q) > 0) and np.all(occupation >= 0) and np.all(number_law >= 0)
    moments = [float(simpson(q ** (1 + j) * number_law, x=np.log(q))) for j in range(3)]
    assert np.isclose(moments[0], 1.0, atol=1e-12, rtol=0)
    np.savetxt(OUT / 'scalar_psd.dat', np.column_stack([q, occupation]), fmt='%.17e')
    write_json(OUT / 'psd_check.json', {
        'raw_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
        'q_range': [float(q[0]), float(q[-1])], 'samples': len(q),
        'zero_entries': int(np.count_nonzero(occupation == 0)),
        'number_mean_second_moment': moments, 'T_ratio': SCALAR_TEMPERATURE_RATIO,
        'mass_eV': 100000.0,
    })


def settings(model, tier):
    tnu = 0.71611
    parameters = {
        'h': H, 'omega_b': 0.02237, 'omega_cdm': 0.12, 'T_cmb': 2.7255,
        'N_ur': 3.046 - (tnu / (4 / 11) ** (1 / 3)) ** 4,
        'A_s': float(np.exp(3.044) * 1e-10), 'n_s': 0.9649,
        'tau_reio': 0.0544, 'YHe': 0.2454, 'gauge': 'synchronous',
        'N_ncdm': 1, 'm_ncdm': '0.06', 'T_ncdm': str(tnu),
        'output': 'mPk', 'z_max_pk': 20, 'ncdm_fluid_approximation': 3,
        'tol_ncdm_bg': 1e-7, 'P_k_max_h/Mpc': 1.03 * K[-1],
    }
    if model == 'scalar':
        trace = 1e-10 * H**2
        parameters.update(
            omega_cdm=trace, N_ncdm=2, m_ncdm='0.06,100000',
            T_ncdm=f'{tnu},{SCALAR_TEMPERATURE_RATIO:.17g}',
            omega_ncdm=f'0,{0.12 - trace:.17g}', use_ncdm_psd_files='0,1',
            ncdm_psd_filenames='results/scalar_psd.dat',
        )
    if tier == 'base':
        parameters.update(l_max_ncdm=18, tol_ncdm_synchronous=3e-4, k_per_decade_for_pk=15)
    else:
        parameters.update(l_max_ncdm=30, tol_ncdm_synchronous=1e-4, k_per_decade_for_pk=26,
                          tol_perturbations_integration=5e-6)
    return parameters


def run(model, tier, background=False):
    parameters = settings(model, tier)
    if background:
        parameters['background_verbose'] = 1
    engine = Class()
    engine.set(parameters)
    print(f'Starting {model} {tier} (background only: {background})', flush=True)
    try:
        engine.compute(['background'] if background else ['fourier'])
        if background:
            return
        spectra = [np.array([engine.pk_lin(float(k * H), z) * H**3 for k in K]) for z in EPOCHS]
        assert all(np.all(np.isfinite(power) & (power > 0)) for power in spectra)
        filename = OUT / f'{model}_{tier}'
        np.savetxt(filename.with_suffix('.csv'), np.column_stack([K, *spectra]), delimiter=',',
                   header='k_h_Mpc,P_z0,P_z20', comments='')
        derived = engine.get_current_derived_parameters(['z_eq', 'age', 'Omega_m', 'Neff'])
        derived.update(Omega_cdm=float(engine.Omega0_cdm()), Omega_ncdm_tot=float(engine.Omega_nu))
        write_json(filename.with_suffix('.json'), {
            'input': parameters, 'derived': derived, 'class_version': __version__,
            'numpy': version('numpy'), 'scipy': version('scipy'), 'classy': version('classy'),
        })
        print(f'Finished {model} {tier}', flush=True)
    finally:
        engine.struct_cleanup()
        engine.empty()


def half_power(k, ratio):
    brackets = np.flatnonzero((ratio[:-1] > 0.5) & (ratio[1:] <= 0.5))
    if not len(brackets):
        raise ValueError('No downward half-power crossing on the reported grid')
    index = brackets[0]
    log_k = np.log(k)
    interpolant = PchipInterpolator(log_k, ratio)
    root = brentq(lambda x: interpolant(x) - 0.5, log_k[index], log_k[index + 1])
    return float(np.exp(root)), k[index:index + 2].tolist(), interpolant


def compare_power(k, scalar, cold):
    ratio = scalar / cold
    assert abs(ratio[0] - 1) < 0.002
    k_half, bracket, interpolant = half_power(k, ratio)
    power_at_half = {}
    for model, power in zip(MODEL_NAMES, (scalar, cold)):
        log_power = PchipInterpolator(np.log(k), np.log(power))(np.log(k_half))
        pk = float(np.exp(log_power))
        power_at_half[model] = {'P_Mpc_over_h_cubed': pk, 'Delta2': k_half**3 * pk / (2 * np.pi**2)}
    return ratio, {
        'k_half_h_Mpc': k_half, 'k_half_per_Mpc': k_half * H, 'bracket_h_Mpc': bracket,
        'ratio_at_kmin': float(ratio[0]), 'ratio_at_kmax': float(ratio[-1]),
        'ratio_at_66p0423_h_Mpc': float(interpolant(np.log(66.04229765647533))),
        'half_power': power_at_half,
    }


def resolution_changes(summary):
    fine, base = [np.genfromtxt(OUT / f'transfer_{t}.csv', delimiter=',', names=True) for t in ('fine', 'base')]
    changes = {}
    for z in EPOCHS:
        label = f'z{z}'
        k_half = summary['fine'][label]['k_half_h_Mpc']
        near = (K >= 0.5 * k_half) & (K <= 1.5 * k_half)
        low = K <= k_half
        ratio_f, ratio_b = fine[f'ratio_{label}'], base[f'ratio_{label}']
        thinned_half, _, _ = half_power(K[::2], ratio_f[::2])
        changes[label] = {
            'base_minus_fine_k_half_percent': 100 * (summary['base'][label]['k_half_h_Mpc'] / k_half - 1),
            'maximum_relative_ratio_shift_percent_0p5_to_1p5_khalf': 100 * float(np.max(abs(ratio_b[near] / ratio_f[near] - 1))),
            'maximum_absolute_ratio_shift_to_khalf': float(np.max(abs(ratio_b[low] - ratio_f[low]))),
            'ratio_coarse_output_grid_khalf_shift_percent': 100 * (thinned_half / k_half - 1),
        }
        for model in MODEL_NAMES:
            field = f'P_{model}_{label}'
            shift = float(np.max(abs(base[field][near] / fine[field][near] - 1)))
            changes[label][f'maximum_relative_{model}_power_shift_percent_0p5_to_1p5_khalf'] = 100 * shift
    return changes


def summarize(tiers):
    if tiers is None:
        have_base = any((OUT / f"{model}_base.csv").exists() for model in MODEL_NAMES)
        tiers = TIERS if have_base else ("fine",)
    summary = {}
    for tier in tiers:
        files = [OUT / f'{model}_{tier}.csv' for model in MODEL_NAMES]
        if not all(path.exists() for path in files):
            raise FileNotFoundError(f"Run the scalar and CDM spectra at {tier} resolution before summarizing.")
        scalar, cold = [np.loadtxt(path, delimiter=',', skiprows=1).T for path in files]
        assert np.array_equal(scalar[0], K) and np.array_equal(cold[0], K)
        columns = [K]
        summary[tier] = {}
        for index, z in enumerate(EPOCHS, start=1):
            ratio, summary[tier][f'z{z}'] = compare_power(K, scalar[index], cold[index])
            columns.extend([scalar[index], cold[index], ratio])
        np.savetxt(OUT / f'transfer_{tier}.csv', np.column_stack(columns), delimiter=',', comments='',
                   header='k_h_Mpc,P_scalar_z0,P_cdm_z0,ratio_z0,P_scalar_z20,P_cdm_z20,ratio_z20')
    if all(tier in summary for tier in TIERS):
        summary['convergence'] = resolution_changes(summary)
    write_json(OUT / 'summary.json', summary)
    print(json.dumps(summary, indent=2))


if __name__ == '__main__':
    os.chdir(ROOT)
    OUT.mkdir(exist_ok=True)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=['prepare', 'run', 'background', 'summarize'])
    parser.add_argument('model', nargs='?', choices=MODEL_NAMES)
    parser.add_argument('tier', nargs='?', choices=TIERS)
    parser.add_argument('--tiers', nargs='+', choices=TIERS,
                        help='Resolution tiers to summarize (default: fine and any existing base runs)')
    args = parser.parse_args()
    if args.action == 'prepare':
        prepare()
    elif args.action == 'summarize':
        summarize(args.tiers)
    else:
        if args.model is None or args.tier is None:
            parser.error('The run and background actions require a model and a resolution tier.')
        run(args.model, args.tier, background=args.action == 'background')
