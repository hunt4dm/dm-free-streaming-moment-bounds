"""Compare full-hierarchy scalar-decay and cold matter powers at z=0 and z=20."""

import argparse
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.interpolate import PchipInterpolator
from scipy.optimize import brentq


def read_curve(table):
    data = np.genfromtxt(table, delimiter=",", names=True)
    k = data["k_h_Mpc"]
    if k.ndim != 1 or k.size < 3 or np.any(np.diff(k) <= 0):
        raise ValueError("The table needs an increasing grid of at least three wavenumbers.")
    if not np.all(np.isfinite(k) & (k > 0)):
        raise ValueError("The wavenumbers must be positive and finite.")
    for epoch in ("z0", "z20"):
        scalar, cold, ratio = (data[f"{name}_{epoch}"] for name in ("P_scalar", "P_cdm", "ratio"))
        if not np.all(np.isfinite([scalar, cold, ratio])) or np.any(scalar <= 0) or np.any(cold <= 0):
            raise ValueError(f"Nonfinite or nonpositive matter power at {epoch}.")
        if not np.allclose(ratio, scalar / cold, rtol=1e-7, atol=0):
            raise ValueError(f"The supplied ratio disagrees with the two powers at {epoch}.")
    ratio = data["ratio_z20"]
    brackets = np.flatnonzero((ratio[:-1] > 0.5) & (ratio[1:] <= 0.5))
    if brackets.size == 0:
        raise ValueError("The table contains no downward half-power crossing.")
    i = brackets[0]
    log_k = np.log(k)
    residual = PchipInterpolator(log_k, ratio - 0.5)
    k_half = np.exp(brentq(residual, log_k[i], log_k[i + 1]))
    return k, data["ratio_z0"], ratio, k_half


def plot(table, pdf):
    k, ratio0, ratio20, k_half = read_curve(table)
    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 9,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "legend.frameon": False,
        "pdf.fonttype": 42,
    })
    # Match the panel dimensions, axis styles and epoch encodings of Fig. 3.
    fig, ax = plt.subplots(figsize=(3.5, 2.8), layout="constrained")
    ax.axhline(0.5, color="#666666", lw=0.8, ls=":", zorder=0)
    ax.semilogx(k, ratio0, color="#294d69", lw=1.7, label="$z=0$")
    marker_k = [0.65, 1.2, 2.3, 4.5, 9, 15, 23, 40, 66, 85, 120, 165, 210, 310, 400, 490, 580]
    markers = [int(np.argmin(abs(np.log(k / target)))) for target in marker_k]
    ax.semilogx(k, ratio20, color="#a75c21", lw=1, ls="--", marker="o",
                markevery=markers, ms=3.15, mfc="white", mew=0.8, label="$z=20$")
    ax.plot(k_half, 0.5, marker="s", ms=4, mfc="white", mec="#1e2830",
            mew=0.9, ls="none", label="Half power ($z=20$)")
    ax.set(xlabel=r"$k$ [$h\,\mathrm{Mpc}^{-1}$]", ylabel=r"$P_J/P_{\rm CDM}$",
           xlim=(0.5, 600), ylim=(0, 1.045))
    ticks = [0.5, 1, 3, 10, 30, 85, 300, 600]
    ax.set_xticks(ticks, [f"{tick:g}" for tick in ticks])
    ax.set_yticks(np.arange(0, 1.01, 0.2))
    ax.legend(fontsize=8, loc="lower left")
    fig.savefig(pdf, metadata={"CreationDate": None, "ModDate": None})
    plt.close(fig)
    print(f"First downward half-power crossing at z=20: {k_half:.9g} h/Mpc")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path, help="Refined CLASS transfer CSV")
    parser.add_argument("pdf", type=Path, help="Destination PDF")
    args = parser.parse_args()
    plot(args.table, args.pdf)
