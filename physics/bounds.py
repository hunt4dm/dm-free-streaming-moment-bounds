"""Mean distances and sharp moment bounds at matter-radiation equality."""
import argparse
import csv
from functools import lru_cache
import json
import sys

import numpy as np
from scipy.integrate import simpson
from scipy.optimize import brentq
from scipy.special import expit, gamma, zeta

from . import background as bg
from .pauli import Band, band_bounds, extremizers, width_envelope
from .production import Decay

T_STAR_KEV = bg.KB * bg.TCMB * (3.91 / 106.75)**(1 / 3) / 1000
REFERENCE_MASS_KEV = {'powerlaw': 3.3102255707937913, 'free_temperature': 2.8280039710182177}


def thermal_moment(order):
    return gamma(3 + order) * (1 - 2.**(-2 - order)) * zeta(3 + order)


def thermal_scale(mass_kev):
    if mass_kev <= 0:
        raise ValueError('Mass must be positive')
    mass_ev = 1000 * mass_kev
    temperature = bg.KB * bg.TCMB * (4 / 11)**(1 / 3) * (94.1 * bg.OMDM / mass_ev)**(1 / 3)
    return temperature / mass_ev


def thermal_rms(mass_kev):
    return thermal_scale(mass_kev) * np.sqrt(thermal_moment(2) / thermal_moment(0))


def fermi_radius(mass_kev):
    return (3 * thermal_moment(0))**(1 / 3) * thermal_scale(mass_kev)


def thermal_distance(mass_kev):
    q = np.geomspace(1.e-9, 90., 1501)
    number = q**3 * expit(-q)
    distance = bg.make_kernel()(q * thermal_scale(mass_kev))
    return simpson(number * distance, x=np.log(q)) / simpson(number, x=np.log(q))


def moment_bounds(mean, B, mass_kev=None):
    if mean <= 0 or B < 1:
        raise ValueError('Positive mean and B ≥ 1 are required')
    kernel = bg.make_kernel()
    lower, upper = kernel(B * mean) / B, kernel(mean)
    a_eff = bg.effective_scale()
    cold_upper = mean * np.log(2 * a_eff / mean)
    cold_lower = mean * np.log(2 * a_eff / (B * mean))
    if mass_kev is not None:
        r_f = fermi_radius(mass_kev)
        bands = extremizers(mean / r_f, B * (mean / r_f)**2)
        lower, upper = band_bounds(bands, r_f, kernel)
        def cold_kernel(r):
            return r * np.log(2 * a_eff / r)
        cold_lower, cold_upper = band_bounds(bands, r_f, cold_kernel)
    return dict(lower_Mpc=lower, upper_Mpc=upper, fractional_width=1 - lower / upper,
                relative_error=(upper - lower) / (upper + lower),
                cold_fractional_width=1 - cold_lower / cold_upper if cold_upper > 0 else None)


def thermal_reference(mass_kev):
    kernel = bg.make_kernel()
    mu = thermal_scale(mass_kev) * thermal_moment(1) / thermal_moment(0)
    B = thermal_moment(2) * thermal_moment(0) / thermal_moment(1)**2
    d_star = thermal_distance(mass_kev)
    mu_star = brentq(lambda r: kernel(r) - d_star, .1 * mu, 2 * mu, xtol=1.e-24)

    def filled_ball(mass):
        return Band(0., 1., 1.).distance(fermi_radius(mass), kernel, order=96)

    m_ball = brentq(lambda m: filled_ball(m) - d_star, .1 * mass_kev, 2 * mass_kev)
    m_edge = mass_kev * (.75 * fermi_radius(mass_kev) / mu)**.75
    m_cross = brentq(lambda m: moment_bounds(mu, B, m)['lower_Mpc'] - d_star,
                     m_edge * 1.00005, 2 * mass_kev)
    return dict(thermal_mass_keV=mass_kev, d_star_Mpc=d_star, mu=mu, B=B, mu_star=mu_star,
                r_F=fermi_radius(mass_kev), filled_ball_mass_keV=m_ball,
                fixed_moments_mass_edge_keV=m_edge, fixed_moments_lower_crossing_keV=m_cross)


def decay_thresholds(rho, bodies, statistics, d_star):
    model = Decay(rho, bodies, statistics)
    kernel = bg.make_kernel()

    @lru_cache(maxsize=None)
    def distances(mass_kev):
        scale = T_STAR_KEV / mass_kev
        mean, second = model.moments(mass_kev)
        weights = model.weights * model.produce(mass_kev)
        B = second / mean**2
        full = weights @ kernel(scale * model.q) / weights.sum()
        values = dict(lower=kernel(scale * mean * B) / B, full=full, upper=kernel(scale * mean))
        if statistics == 'fermion':
            q_f = np.cbrt(3 * model.number_scale / mass_kev)
            bands = extremizers(mean / q_f, second / q_f**2)
            values['pauli_lower'], values['pauli_upper'] = band_bounds(bands, scale * q_f, kernel)
        return values

    edges = ['lower', 'full', 'upper']
    if statistics == 'fermion':
        edges += ['pauli_lower', 'pauli_upper']
    result = {}
    for edge in edges:
        result[edge + '_keV'] = brentq(lambda m: distances(m)[edge] - d_star, .6, 24., xtol=2.e-10)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)

    moments = commands.add_parser('moments', help='Bounds in Mpc for prescribed moments')
    moments.add_argument('--mean', type=float, required=True, help='Mean present momentum per unit mass')
    moments.add_argument('--B', type=float, required=True)
    moments.add_argument('--fermion-mass', type=float, help='Two-state fermion mass in keV')

    thermal = commands.add_parser('thermal', help='Thermal calibration and filled-ball thresholds')
    thermal.add_argument('--history', choices=REFERENCE_MASS_KEV, default='powerlaw')
    thermal.add_argument('--mass', type=float, help='Override the baseline thermal mass in keV')

    envelope = commands.add_parser('envelope', help='Width envelope over expansion histories')
    envelope.add_argument('--mean-over-rf', type=float, required=True)
    envelope.add_argument('--B', type=float, required=True)

    decay = commands.add_parser('decay', help='CSV of distance-matched masses for decay models')
    decay.add_argument('--bodies', type=int, choices=[2, 3], required=True)
    decay.add_argument('--particle', choices=['scalar', 'fermion'], required=True)
    decay.add_argument('--rho', type=float, nargs='+', help='Default: 37 points from 0 to 0.9')
    decay.add_argument('--history', choices=REFERENCE_MASS_KEV, default='powerlaw')
    reference = decay.add_mutually_exclusive_group()
    reference.add_argument('--target', type=float, help='Override the baseline reference distance in Mpc')
    reference.add_argument('--thermal-mass', type=float, help='Override the baseline thermal mass in keV')
    args = parser.parse_args()
    if args.command == 'moments':
        print(json.dumps(moment_bounds(args.mean, args.B, args.fermion_mass), indent=2))
    elif args.command == 'thermal':
        mass = REFERENCE_MASS_KEV[args.history] if args.mass is None else args.mass
        print(json.dumps(thermal_reference(mass), indent=2))
    elif args.command == 'envelope':
        low, high = width_envelope(args.mean_over_rf, args.B)
        print(json.dumps(dict(supremum_lower=low, supremum_upper=high), indent=2))
    elif args.command == 'decay':
        ratios = np.linspace(0., .9, 37) if args.rho is None else args.rho
        mass = REFERENCE_MASS_KEV[args.history] if args.thermal_mass is None else args.thermal_mass
        target = thermal_distance(mass) if args.target is None else args.target
        statistics = 'boson' if args.particle == 'scalar' else 'fermion'
        writer = None
        for rho in ratios:
            row = dict(rho=rho, target_Mpc=target, **decay_thresholds(rho, args.bodies, statistics, target))
            if writer is None:
                writer = csv.DictWriter(sys.stdout, fieldnames=row)
                writer.writeheader()
            writer.writerow(row)


if __name__ == '__main__':
    main()
