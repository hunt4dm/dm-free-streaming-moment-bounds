"""Plot the Figure 2 momenta and number fractions from the finite-start scan."""
import argparse
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def render(data_dir, output, png=None):
    scan = np.genfromtxt(data_dir / "finite_production.csv", delimiter=",", names=True)
    metadata = json.loads((data_dir / "finite_production.json").read_text())
    start = scan["start_over_mu"]
    transition = metadata["transition_start_over_mu"]
    example, = np.flatnonzero(start == 1.)
    plt.rcParams.update({
        "font.size": 9, "font.family": "DejaVu Sans",
        "axes.spines.top": False, "axes.spines.right": False,
        "legend.frameon": False, "pdf.fonttype": 42,
    })
    fig, axes = plt.subplots(1, 2, figsize=(7, 2.75), layout="constrained")
    series = [
        (("lower_node_over_mu", r"$x_*/\mu$"), ("upper_node_over_mu", r"$y_*/\mu$")),
        (("lower_number_fraction", r"$1-p_*$"), ("upper_number_fraction", r"$p_*$")),
    ]
    styles = [("#294d69", "-"), ("#ad641e", "--")]
    for ax, panel in zip(axes, series):
        ax.axvline(transition, color="#888888", ls=":", lw=.9, zorder=0)
        ax.set_xscale("log")
        ax.set(xlim=(.1, 3.), xlabel=r"Production epoch, $a_{\mathrm{i}}/\mu$")
        ax.set_xticks([.1, .3, 1, 3], ["0.1", "0.3", "1", "3"])
        for (key, label), (color, linestyle) in zip(panel, styles):
            values = scan[key]
            ax.plot(start, values, color=color, ls=linestyle, lw=1.7, label=label)
            ax.plot(1., values[example], "o", color=color, ms=3.8)
        ax.legend(loc="upper left", fontsize=9)
    axes[0].set(ylabel="Momentum in units of the mean", ylim=(-.12, 5.8))
    axes[0].annotate(r"$a_{\mathrm{i}}/\mu\simeq" + f"{transition:.3f}" + r"$",
                     xy=(transition, 5.6), xytext=(-5, 0), textcoords="offset points",
                     ha="right", va="top", fontsize=8)
    axes[1].set(ylabel="Particle number fraction", ylim=(0, 1))
    fig.savefig(output, metadata={"CreationDate": None})
    if png is not None:
        fig.savefig(png, dpi=300)
    plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data-dir", type=Path, default=Path(__file__).resolve().parents[1] / "data/results")
    parser.add_argument("--output", type=Path, default=Path("finite_production.pdf"))
    args = parser.parse_args()
    render(args.data_dir, args.output)
