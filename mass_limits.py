"""One-sided 95% credible lower mass limits from the HIRES/MIKE flux likelihood."""
import argparse
import csv
import sys
from pathlib import Path

import numpy as np
from scipy.integrate import cumulative_trapezoid
from scipy.interpolate import PchipInterpolator
from scipy.special import logsumexp


CHANNELS = ("thermal", "two_scalar", "two_fermion", "three_scalar", "three_fermion")
GRIDS = Path(__file__).resolve().parent / "grids" / "baseline"


def xi_nodes(channel, rho, inverse_mass):
    if channel == "thermal":
        return inverse_mass.copy()
    from physics.bounds import T_STAR_KEV, thermal_rms
    from physics.production import Decay

    bodies = 2 if channel.startswith("two_") else 3
    statistics = "fermion" if channel.endswith("_fermion") else "boson"
    model = Decay(float(rho), bodies, statistics)
    xi = np.zeros_like(inverse_mass)
    scale = T_STAR_KEV / thermal_rms(1.0)
    for i, u in enumerate(inverse_mass[1:], start=1):
        mean_square = model.moments(1.0 / u)[1]
        xi[i] = (scale * u * np.sqrt(mean_square)) ** 0.75
    return xi


def mass_quantile(grid, density, to_inverse_mass):
    cdf = cumulative_trapezoid(density, grid, initial=0)
    q95 = np.interp(0.95 * cdf[-1], cdf, grid)
    return float(1.0 / to_inverse_mass(q95))


def mass_limit(u, loglike, xi=None, xi_max=None):
    if u[0] != 0 or np.any(np.diff(u) <= 0) or not np.isclose(u[-1], 1 / 0.75):
        raise ValueError("The mass grid must cover the prior from the cold limit to 0.75 keV.")
    loglike = loglike - np.max(loglike)
    sample = np.linspace(0, u[-1], 5001 if xi is None else 30001)
    density = np.exp(PchipInterpolator(u, loglike)(sample))
    if xi is not None:
        # Some three-body mass nodes differ only at floating-point precision.
        keep = np.r_[True, np.diff(u) > 1.e-13]
        if np.any(np.diff(xi[keep]) <= 0):
            raise ValueError("The rms momentum prior must increase with inverse mass.")
        if xi_max is not None:
            if not 0 < xi_max <= xi[-1]:
                raise ValueError("The requested xi endpoint lies outside the calculated grid.")
            sample = np.linspace(0, xi_max, 30001)
            density = np.exp(PchipInterpolator(xi[keep], loglike[keep])(sample))
            return mass_quantile(sample, density, PchipInterpolator(xi[keep], u[keep]))
        density *= PchipInterpolator(u[keep], xi[keep]).derivative()(sample)
    return mass_quantile(sample, density, lambda q: q)


def limits(folder, channel, method, prior, xi_max, selected_rho):
    with np.load(folder / f"{channel}.npz", allow_pickle=False) as grid:
        methods = grid["methods"].tolist()
        if method not in methods:
            raise ValueError(f"{channel}: available template weights are {methods}")
        j = methods.index(method)
        mass = grid["mass_keV"]
        ratios = grid["rho"] if "rho" in grid else np.zeros(len(mass))
        histories = grid["history"]
        reduced = "log_marginal" in grid
        curves = grid["log_marginal"][:, :, j] if reduced else grid["logL"][:, :, j, :]
    nodes = np.unique(ratios)
    if selected_rho is not None and channel != "thermal":
        nodes = nodes[np.isclose(nodes, selected_rho, atol=1.e-9, rtol=0)]
        if len(nodes) != 1:
            raise ValueError(f"{channel}: no mass-ratio grid at {selected_rho}")
    for rho in nodes:
        ids = np.flatnonzero(ratios == rho)
        ids = ids[np.argsort(1 / mass[ids])]
        u = 1 / mass[ids]
        loglike = curves[ids]
        if not reduced:
            loglike = logsumexp(loglike - loglike[:1], axis=-1) - np.log(loglike.shape[-1])
        xi = xi_nodes(channel, rho, u) if prior == "xi" else None
        for gas, values in zip(histories, loglike.T):
            yield (channel, "" if channel == "thermal" else f"{rho:g}", gas,
                   method, prior, mass_limit(u, values, xi, xi_max))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grids", type=Path, default=GRIDS,
                        help="Directory of stored marginal grids or forest.run score outputs.")
    parser.add_argument("--channel", choices=CHANNELS, action="append")
    parser.add_argument("--rho", type=float, help="Bath-daughter to parent mass ratio.")
    parser.add_argument("--weights", choices=("bounded", "regularized", "distance"), default="bounded")
    parser.add_argument("--prior", choices=("inverse_mass", "xi"), default="inverse_mass")
    parser.add_argument("--xi-max", type=float, help="Restrict the xi prior to [0, XI_MAX].")
    args = parser.parse_args()
    if args.xi_max is not None and args.prior != "xi":
        parser.error("--xi-max requires --prior xi")
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("channel", "rho", "gas_history", "template_weights", "mass_prior", "m95_keV"))
    for channel in args.channel or CHANNELS:
        writer.writerows(limits(args.grids, channel, args.weights, args.prior, args.xi_max, args.rho))


if __name__ == "__main__":
    main()
