"""One-factor CLASS checks of the matched, equal-distance pair.

From the repository root, after the present-day spectra are available:
  python src/power_controls.py --results results --out results/power_controls
Individual cases can be run in separate processes with --cases.
"""
import argparse
import csv
import json
from pathlib import Path
from time import monotonic

import numpy as np
from scipy.interpolate import PchipInterpolator
from scipy.optimize import brentq

CASES = ("trace-0.65", "trace-matched", "fluid-cdm", "fluid-0.65", "fluid-matched")
PAIR = ("0.65", "matched")
TRACE_OMEGA = 1e-8


def load_spectrum(path):
    k, power = np.loadtxt(path, delimiter=",", skiprows=1).T
    if np.any(np.diff(k) <= 0) or not np.all(np.isfinite(power) & (power > 0)):
        raise ValueError(f"Invalid spectrum in {path}")
    return k, power


def half_power(k, ratio):
    brackets = np.flatnonzero((ratio[:-1] > 0.5) & (ratio[1:] <= 0.5))
    if not len(brackets):
        return None
    j = brackets[0]
    log_k = np.log(k)
    interpolant = PchipInterpolator(log_k, ratio)
    return float(np.exp(brentq(lambda x: interpolant(x) - 0.5, log_k[j], log_k[j+1])))


def compute_case(results, out, case):
    from classy import Class, __version__
    control, label = case.split("-")
    params = json.loads((results / f"parameters_{label}_base.json").read_text())["input"]
    k, _ = load_spectrum(results / f"pk_{label}_base.csv")
    if control == "trace":
        species = [float(x) for x in params["omega_ncdm"].split(",")]
        budget = params["omega_cdm"] + species[1]
        params["omega_cdm"] = TRACE_OMEGA * params["h"]**2
        params["omega_ncdm"] = f"0,{budget - params['omega_cdm']}"
    else:
        params["ncdm_fluid_approximation"] = 2
    physical_params = params.copy()
    if "ncdm_psd_filenames" in params:
        params["ncdm_psd_filenames"] = str((results / params["ncdm_psd_filenames"]).resolve())
    engine = Class()
    started = monotonic()
    try:
        engine.set(params)
        engine.compute()
        h = engine.h()
        power = np.array([engine.pk_lin(float(ki*h), 0.)*h**3 for ki in k])
        if not np.all(np.isfinite(power) & (power > 0)):
            raise ArithmeticError(f"Nonpositive or nonfinite linear power for {case}")
        metadata = {"case": case, "class_version": __version__, "input": physical_params,
                    "derived_Omega_cdm": float(engine.Omega0_cdm()),
                    "seconds": round(monotonic()-started, 2)}
    finally:
        engine.struct_cleanup()
        engine.empty()
    np.savetxt(out / f"pk_{case}.csv", np.column_stack([k, power]), delimiter=",",
               header="k_h_per_Mpc,P_total_Mpc_over_h_cubed", comments="")
    (out / f"parameters_{case}.json").write_text(json.dumps(metadata, indent=2)+"\n")
    print(f'{case} completed in {metadata["seconds"]} s', flush=True)


def summarize(results, out):
    grid, _ = load_spectrum(results / "pk_cdm_fine.csv")

    def read(directory, name):
        k, power = load_spectrum(directory / f"pk_{name}.csv")
        if not np.array_equal(k, grid):
            raise ValueError(f"Inconsistent k grid in {name}")
        return power

    def pair_at(ratios, index, cdm):
        reference, matched = ratios["0.65"][index], ratios["matched"][index]
        delta2_cdm = float(grid[index]**3*cdm[index]/(2*np.pi**2))
        half_ref = half_power(grid, ratios["0.65"])
        at_half = PchipInterpolator(np.log(grid), ratios["matched"])(np.log(half_ref))
        return {"k_h_Mpc": float(grid[index]), "reference_over_cdm": float(reference),
                "matched_over_cdm": float(matched),
                "matched_relative_to_reference_percent": float(100*(matched/reference-1)),
                "delta2": {"cdm": delta2_cdm, "0.65": float(reference*delta2_cdm),
                           "matched": float(matched*delta2_cdm)},
                "matched_over_cdm_at_reference_half": float(at_half)}

    fine = {label: read(results, f"{label}_fine") for label in PAIR}
    index = int(np.argmax(np.abs(fine["matched"]/fine["0.65"]-1)))
    summary = {"cutoffs_h_Mpc": {}, "equal_path": {}}
    for precision in ("base", "fine", "split"):
        cold = read(results, "cdm_" + ("fine" if precision == "split" else precision))
        labels = ("0.40", "0.90") if precision == "split" else ("0.40", "0.65", "0.90", "matched")
        ratios = {label: read(results, f"{label}_{precision}")/cold for label in labels}
        summary["cutoffs_h_Mpc"][precision] = {label: half_power(grid, value) for label, value in ratios.items()}
        if precision != "split":
            summary["equal_path"][precision] = pair_at(ratios, index, cold)
    base = summary["cutoffs_h_Mpc"]["base"]
    for control in ("trace", "fluid"):
        cold = read(results, "cdm_base") if control == "trace" else read(out, "fluid-cdm")
        ratios = {label: read(out, f"{control}-{label}") / cold for label in PAIR}
        cutoffs = {label: half_power(grid, ratio) for label, ratio in ratios.items()}
        summary["cutoffs_h_Mpc"][control] = cutoffs
        summary["equal_path"][control] = pair_at(ratios, index, cold)
        summary[control+"_cutoff_shift_vs_base_percent"] = {
            label: None if value is None else 100*(value/base[label]-1)
            for label, value in cutoffs.items()}
    (out / "power_checks.json").write_text(json.dumps(summary, indent=2)+"\n")
    cutoffs = summary["cutoffs_h_Mpc"]
    with (out / "cutoff_convergence.csv").open("w", newline="") as file:
        writer = csv.writer(file)
        writer.writerow(("model", "base_h_Mpc", "fine_h_Mpc", "split_h_Mpc",
                         "base_minus_fine_percent_of_fine", "split_minus_fine_percent_of_fine"))
        for label, fine_cut in cutoffs["fine"].items():
            base_cut = cutoffs["base"][label]
            split_cut = cutoffs["split"].get(label)
            split_pct = "" if split_cut is None else 100*(split_cut/fine_cut-1)
            writer.writerow((label, base_cut, fine_cut, split_cut, 100*(base_cut/fine_cut-1), split_pct))
    with (out / "equal_path_controls.csv").open("w", newline="") as file:
        writer = csv.writer(file)
        writer.writerow(("configuration", "k_h_Mpc", "P_M_over_CDM", "P_065_over_CDM",
                         "M_minus_065_as_percent_of_065", "k_half_M_h_Mpc", "k_half_065_h_Mpc"))
        for name, sample in summary["equal_path"].items():
            writer.writerow((name, sample["k_h_Mpc"], sample["matched_over_cdm"],
                             sample["reference_over_cdm"], sample["matched_relative_to_reference_percent"],
                             cutoffs[name]["matched"], cutoffs[name]["0.65"]))
    print(json.dumps(summary, indent=2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--results", type=Path, default=Path("results"))
    parser.add_argument("--out", type=Path, default=Path("results/power_controls"))
    parser.add_argument("--cases", choices=CASES, nargs="+", default=CASES)
    parser.add_argument("--stage", choices=("all", "run", "summarize"), default="all")
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    if args.stage in ("all", "run"):
        for case in args.cases:
            compute_case(args.results, args.out, case)
    if args.stage in ("all", "summarize"):
        summarize(args.results, args.out)


if __name__ == "__main__":
    main()
