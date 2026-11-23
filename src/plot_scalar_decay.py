"""Render the scalar-decay spectrum and path bounds, or calculate their figure tables."""
import argparse
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patheffects as pe
import numpy as np


def rebuild(result_dir, data_dir):
    from scipy.integrate import quad, simpson
    from scipy.optimize import brentq
    from scipy.special import roots_legendre

    import model as reference
    result = json.loads((result_dir / "primary_results.json").read_text())
    baseline, physical, inputs = result["baseline"], result["physical"], result["inputs"]
    spectrum = np.genfromtxt(result_dir / "absolute_psd.csv", delimiter=",", names=True)
    q = spectrum["q"]
    number_per_log = q * spectrum["g_number_density"]
    log_q = np.log(q)
    r = q * inputs["r_per_q"]
    mu, breadth = baseline["mean_r"], baseline["B"]
    start = inputs["a_end"]
    upper_node = breadth * mu
    nodes, weights = roots_legendre(baseline["na"])

    def paths(end):
        low = np.arcsinh(start / r)
        half = (np.arcsinh(end / r) - low) / 2
        a = r[:, None] * np.sinh(low[:, None] + half[:, None] * (1 + nodes))
        return reference.C / (100 * reference.H) * r * half * (reference.inverse_root_total(a) @ weights)

    def residual(log_start, end):
        # a times the integrand of K'(0)+K'(y)-2K(y)/y, without W.
        # Rationalizing 1-t avoids cancellation when a >> y.
        def integrand(log_a):
            a = np.exp(log_a)
            hyp = np.hypot(a, upper_node)
            t = a / hyp
            one_minus_t = upper_node**2 / (hyp * (hyp + a))
            return reference.inverse_root_total(a) * one_minus_t * (1 - t - t*t)
        return reference.C / (100 * reference.H) * quad(
            integrand, log_start, np.log(end), epsabs=1e-12, epsrel=1e-10
        )[0]

    # The single-particle upper envelope is unattained for this positive variance.
    # The residual integrand changes sign once from positive to negative as a increases.
    # A positive integral at A=1 therefore establishes a positive integral at every earlier A.
    final_residual = residual(np.log(start), 1.)
    assert final_residual > 0
    threshold = np.exp(brentq(lambda z: residual(z, 1.), np.log(0.1 * mu), np.log(1.2 * mu)))
    ends = np.unique(np.r_[np.geomspace(1e-11, 1., 151), mu, reference.AEQ])
    rows = []
    for end in ends:
        lower = reference.kernel(upper_node, end=end, start=start) / breadth
        upper = reference.kernel(mu, end=end, start=start)
        mean = simpson(number_per_log * paths(end), x=log_q)
        assert lower <= mean <= upper
        rows.append([end, lower, mean, upper])
    _, lower, mean, upper = rows[-1]
    np.testing.assert_allclose([lower, mean, upper],
                               [physical["lower_Mpc"], baseline["distance_Mpc"], physical["upper_Mpc"]],
                               rtol=3e-10, atol=0)
    path_density = number_per_log * paths(1.) / mean
    np.testing.assert_allclose([simpson(number_per_log, x=log_q), simpson(path_density, x=log_q)],
                               [1., 1.], rtol=3e-11)
    data_dir.mkdir(parents=True, exist_ok=True)
    np.savetxt(data_dir / "scalar_spectrum.csv",
               np.column_stack([r / mu, number_per_log, path_density]), delimiter=",",
               header="r_over_mu,number_per_dlnr,path_fraction_per_dlnr", comments="", fmt="%.12e")
    np.savetxt(data_dir / "scalar_paths.csv", rows, delimiter=",",
               header="A,minimum_Mpc,mean_Mpc,supremum_Mpc", comments="", fmt="%.12e")
    quantiles = physical["number_production_quantiles_x"]
    data = {
        "mean_r": mu, "B": breadth, "equality_a": reference.AEQ,
        "production_10_90_x": [quantiles["0.1"], quantiles["0.9"]],
        "production_10_90_a_over_mu": [quantiles[p] * inputs["a_start"] / mu for p in ["0.1", "0.9"]],
        "common_start_over_mu": start / mu,
        "hypothetical_scalar_transition_a_over_mu": threshold / mu,
        "positive_final_tangency_residual_Mpc": final_residual,
        "today_width_over_supremum": (upper - lower) / upper,
        "today_mean_position_in_interval": (mean - lower) / (upper - lower),
    }
    (data_dir / "scalar_summary.json").write_text(json.dumps(data, indent=2) + "\n")


def render(data_dir, output):
    spectrum = np.genfromtxt(data_dir / "scalar_spectrum.csv", delimiter=",", names=True)
    paths = np.genfromtxt(data_dir / "scalar_paths.csv", delimiter=",", names=True)
    summary = json.loads((data_dir / "scalar_summary.json").read_text())
    plt.rcParams.update({"font.size": 9, "font.family": "DejaVu Sans", "axes.spines.top": False,
                         "axes.spines.right": False, "legend.frameon": False, "pdf.fonttype": 42})
    fig, (momentum, distance) = plt.subplots(1, 2, figsize=(7.1, 2.65), layout="constrained")
    number_color, path_color, boundary_color = "#294d69", "#ab5134", "#41645e"
    momentum.semilogx(spectrum["r_over_mu"], spectrum["number_per_dlnr"], color=number_color,
                      lw=1.8, label="Particle number")
    momentum.semilogx(spectrum["r_over_mu"], spectrum["path_fraction_per_dlnr"], color=path_color,
                      lw=1.8, ls="--", label="Mean path today")
    momentum.set(xlim=(.015, 10), ylim=(0, .8), xlabel=r"Momentum in units of the mean, $r/\mu$",
                 ylabel=r"Fraction per unit $\ln r$")
    momentum.set_yticks(np.linspace(0, .8, 9))

    epoch = paths["A"]
    minimum = paths["minimum_Mpc"] / paths["supremum_Mpc"]
    mean = paths["mean_Mpc"] / paths["supremum_Mpc"]
    distance.set_xscale("log")
    distance.fill_between(epoch, minimum, 1., facecolor="#e0eeeb", edgecolor="none", zorder=0)
    for key, label in (("mean_r", r"$A=\mu$"), ("equality_a", r"$a_{\rm eq}$")):
        event = summary[key]
        distance.axvline(event, color="#666666", lw=.8, ls=":", zorder=-1)
        distance.text(event, .708, label, ha="center", va="bottom", fontsize=8,
                      bbox=dict(facecolor="white", edgecolor="none", pad=.5))
    lower, = distance.plot(epoch, minimum, color=boundary_color, lw=1., zorder=2)
    mean_curve, = distance.plot(epoch, mean, color=path_color, lw=1.7, zorder=3)
    # The two curves coincide to plotting precision at early times. Put the
    # upper bound in front so that the mean remains visible in the dash gaps.
    upper = distance.axhline(1., color=boundary_color, lw=1., dashes=(4.5, 3.5), zorder=4)
    upper.set_path_effects([pe.Stroke(linewidth=2.3, foreground="white"), pe.Normal()])
    samples, = distance.plot(epoch[5::33], mean[5::33], "o", color=path_color,
                             markersize=3.8, markerfacecolor="none", markeredgewidth=.8, zorder=5)
    distance.set(xlim=(epoch[0], 1.), ylim=(.705, 1.014), xlabel=r"Observation scale factor, $A$",
                 ylabel=r"Mean path / $K_{\mathrm{i},A}(\mu)$")
    distance.set_xticks([1e-11, 1e-8, 1e-5, 1e-2, 1])

    legend_style = dict(loc="lower center", bbox_to_anchor=(.5, 1.), fontsize=8,
                        handlelength=1.9, handletextpad=.45, columnspacing=1.05,
                        borderaxespad=.65, borderpad=0)
    distance.legend([lower, (mean_curve, samples), upper], ["Minimum", "Decay mean", "Supremum"],
                    ncols=3, **legend_style)
    momentum.legend(ncols=2, **legend_style)
    fig.savefig(output, metadata={"CreationDate": None})
    plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="Scalar-decay result directory used to regenerate the plotted data")
    parser.add_argument("--data-dir", type=Path, help="Figure table directory")
    parser.add_argument("--output", type=Path, default=Path("scalar_decay.pdf"))
    args = parser.parse_args()
    data_dir = args.data_dir or args.source or Path(__file__).resolve().parents[1] / "data/scalar_figure"
    if args.source:
        rebuild(args.source, data_dir)
    render(data_dir, args.output)
