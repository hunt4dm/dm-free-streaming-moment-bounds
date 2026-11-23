"""Render the benchmark and matched-pair power spectra at redshifts 0 and 20."""
import argparse
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
from matplotlib import pyplot as plt
import numpy as np
from scipy.interpolate import PchipInterpolator
from scipy.optimize import brentq


COLUMNS = ("k_h_per_Mpc", "P040_over_PCDM_z0", "P065_over_PCDM_z0",
           "P090_over_PCDM_z0", "PM_over_P065_z0", "PM_over_P065_z20")
MIXTURES = (("0.40", "#117788", "-"), ("0.65", "#995108", "--"),
            ("0.90", "#743690", "-."))


def read_spectrum(path, column, grid=None):
    data = np.genfromtxt(path, delimiter=",", names=True)
    k = data["k_h_per_Mpc"]
    power = data[column]
    if not (np.all(np.isfinite(k)) and np.all(k > 0) and np.all(np.diff(k) > 0)
            and np.all(np.isfinite(power)) and np.all(power > 0)):
        raise ValueError(f"Invalid spectrum in {path}")
    if grid is not None and not np.array_equal(k, grid):
        raise ValueError(f"Inconsistent wavenumber grid in {path}")
    return k, power


def export_table(results, high_z, path):
    field = "P_total_Mpc_over_h_cubed"
    k, cold = read_spectrum(results / "pk_cdm_fine.csv", field)
    spectra = {name: read_spectrum(results / f"pk_{name}_fine.csv", field, k)[1]
               for name in ("0.40", "0.65", "0.90", "matched")}
    high = {name: read_spectrum(high_z / f"pk_z20_{name}_fine.csv",
                                "P_z20_Mpc_over_h_cubed", k)[1]
            for name in ("0.65", "matched")}
    data = np.column_stack([k, *(spectra[name] / cold for name, _, _ in MIXTURES),
                            spectra["matched"] / spectra["0.65"], high["matched"] / high["0.65"]])
    np.savetxt(path, data, delimiter=",", header=",".join(COLUMNS), comments="")


def endpoint_crossings(k, low, high):
    """Use the original shape-preserving interpolation in log k past both half-power scales."""
    log_k = np.log(k)
    low_curve = PchipInterpolator(log_k, low)
    high_curve = PchipInterpolator(log_k, high)
    delta = high - low
    changes = np.flatnonzero(np.signbit(delta[1:]) != np.signbit(delta[:-1]))
    for i in changes:
        root = brentq(lambda t: high_curve(t) - low_curve(t), log_k[i], log_k[i+1])
        ratio = low_curve(root)
        if ratio < 0.5:
            yield np.exp(root), ratio


def render(table, pdf, png=None):
    data = np.genfromtxt(table, delimiter=",", names=True)
    if data.dtype.names != COLUMNS:
        raise ValueError("Unexpected plotting-table header")
    k, low, mid, high, pair0, pair20 = (data[name] for name in COLUMNS)
    if not all(np.isfinite(data[name]).all() and (data[name] > 0).all() for name in COLUMNS):
        raise ValueError("Nonpositive or missing power or wavenumber")
    plt.rcParams.update({"font.size": 9, "font.family": "DejaVu Sans",
                         "axes.spines.top": False, "axes.spines.right": False,
                         "legend.frameon": False, "pdf.fonttype": 42})
    fig, (left, right) = plt.subplots(1, 2, figsize=(7, 2.8), layout="constrained")
    for ratio, (name, color, style) in zip((low, mid, high), MIXTURES):
        left.semilogx(k, ratio, color=color, ls=style, lw=1.6, label=f"$w={name}$")
    left.axhline(.5, color="#666666", lw=.8, ls=":", zorder=0)
    for cross_k, cross_power in endpoint_crossings(k, low, high):
        left.plot(cross_k, cross_power, marker="D", ms=4, mfc="white", mec="#1e2830",
                  mew=.9, ls="none", label="Endpoint crossing")
    left.set(ylabel=r"$P_{w}/P_{\rm CDM}$", ylim=(0, 1.045))
    left.legend(fontsize=8, loc="lower left")

    right.axhline(1, color="#666666", lw=.8, ls=":", zorder=0)
    right.semilogx(k, pair0, color="#294d69", lw=1.7, label="$z=0$")
    # Sample the same fine output grid more densely around the small-scale trough.
    marker_k = [0.65, 1.2, 2.3, 4.5, 9, 15, 23, 31, 40, 48, 56, 66, 75, 83]
    markers = [int(np.argmin(abs(np.log(k/target)))) for target in marker_k]
    right.semilogx(k, pair20, color="#a75c21", lw=1, ls="--", marker="o",
                   markevery=markers, ms=3.15, mfc="white", mew=.8, label="$z=20$")
    right.set(ylabel=r"$P_{\rm M}/P_{0.65}$")
    right.set_yticks([.85, .90, .95, 1])
    right.legend(fontsize=8, loc="lower left")
    for axis in (left, right):
        axis.set(xlabel=r"$k$ [$h\,\mathrm{Mpc}^{-1}$]", xlim=(.5, 85))
        axis.set_xticks([.5, 1, 3, 10, 30, 85], ["0.5", "1", "3", "10", "30", "85"])
    fig.savefig(pdf, metadata={"CreationDate": None})
    if png is not None:
        fig.savefig(png, dpi=300)
    plt.close(fig)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=Path, help="CSV containing the plotted ratios")
    parser.add_argument("--pdf", type=Path, default=Path("linear_power.pdf"))
    parser.add_argument("--png", type=Path, help="Optional raster copy")
    parser.add_argument("--results", type=Path, help="Fine z=0 spectrum directory")
    parser.add_argument("--high-z", type=Path, help="Fine z=20 spectrum directory")
    args = parser.parse_args()
    if (args.results is None) != (args.high_z is None):
        parser.error("Pass --results and --high-z together to rebuild the table")
    if args.results is not None:
        table = args.table or args.results / "linear_power_data.csv"
        export_table(args.results, args.high_z, table)
    else:
        table = args.table or Path(__file__).resolve().parents[1] / "data/power_figure/linear_power_data.csv"
    render(table, args.pdf, args.png)


if __name__ == "__main__":
    main()
