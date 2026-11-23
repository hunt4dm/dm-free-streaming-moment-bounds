"""Render Figure 1 from the distance and momentum tables."""
import argparse
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def render(data_dir, output, markers=None, png=None):
    distances = np.genfromtxt(data_dir / "distance_envelope.csv", delimiter=",", names=True)
    spectra = np.genfromtxt(data_dir / "distribution_curves.csv", delimiter=",", names=True)
    if markers is None:
        benchmarks = np.genfromtxt(data_dir / "benchmarks.csv", delimiter=",", names=True)
        markers = zip(benchmarks["w"], benchmarks["today_Mpc"])
    today = distances[distances["a_end"] == 1.]
    plt.rcParams.update({"font.size": 9, "font.family": "DejaVu Sans", "axes.spines.top": False,
                         "axes.spines.right": False, "legend.frameon": False, "pdf.fonttype": 42})
    fig, (distance, momentum) = plt.subplots(1, 2, figsize=(7, 2.75), layout="constrained")
    lower, upper = today["lower_Mpc"][0], today["upper_Mpc"][0]
    distance.axhspan(lower, upper, facecolor="#e0eeeb", edgecolor="none")
    distance.axhline(upper, color="#41645e", lw=1., ls="--")
    distance.axhline(lower, color="#41645e", lw=1.)
    distance.annotate("Supremum (approached)", (.35, upper), xytext=(0, 3),
                      textcoords="offset points", va="bottom", fontsize=8)
    distance.annotate("Minimum (attained)", (.35, lower), xytext=(0, -3),
                      textcoords="offset points", va="top", fontsize=8)
    distance.plot(today["w"], today["mean_Mpc"], color="#223b49", lw=1.6)
    label_anchor = np.interp(.60, today["w"], today["mean_Mpc"])
    distance.annotate("Two-component mixtures", (.60, label_anchor), xytext=(.43, .1227),
                      fontsize=8, arrowprops={"arrowstyle": "-", "color": "#42515a", "lw": .75})
    styles = [("#117788", "-"), ("#995108", "--"), ("#743690", "-.")]
    for (w, mean), (color, linestyle) in zip(markers, styles):
        distance.plot(w, mean, marker="o", color=color, ms=4)
        curve = spectra[spectra["w"] == w]
        momentum.semilogx(curve["r_over_mean"], curve["dP_dlogr"], color=color,
                          ls=linestyle, lw=1.6, label=f"$w={w:.2f}$")
    distance.set(xlabel="Number fraction in the colder component, $w$",
                 ylabel="Mean comoving distance [Mpc]", xlim=(1/3, 1), ylim=(.115, .127))
    distance.set_xticks([1/3, .5, .75, 1], [r"$1/3$", "0.5", "0.75", "1"])
    momentum.set(xlim=(.015, 14), ylim=(0, .57), xlabel=r"Momentum in units of the mean, $r/\mu$",
                 ylabel=r"Fraction per unit $\ln r$")
    momentum.legend(fontsize=8)
    fig.savefig(output, metadata={"CreationDate": None})
    if png is not None:
        fig.savefig(png, dpi=300)
    plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data-dir", type=Path, default=Path(__file__).resolve().parents[1] / "data/results")
    parser.add_argument("--output", type=Path, default=Path("distances.pdf"))
    args = parser.parse_args()
    render(args.data_dir, args.output)
