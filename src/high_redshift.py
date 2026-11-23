"""Full-hierarchy z=20 linear spectra and a same-run z=0 reproduction check.

Run after the base and fine z=0 production spectra exist:
  python src/high_redshift.py --results results --out results/power_controls
"""
import argparse
import json
from pathlib import Path
from time import monotonic

import numpy as np
from power_controls import half_power, load_spectrum

LABELS = ("cdm", "0.65", "matched")
EPOCH = 20


def run_spectrum(results, out, label, precision):
    from classy import Class, __version__
    settings = json.loads((results / f"parameters_{label}_{precision}.json").read_text())["input"]
    settings["z_max_pk"] = EPOCH
    params = settings.copy()
    if "ncdm_psd_filenames" in params:
        params["ncdm_psd_filenames"] = str((results / params["ncdm_psd_filenames"]).resolve())
    k, original = load_spectrum(results / f"pk_{label}_{precision}.csv")
    engine = Class()
    started = monotonic()
    try:
        engine.set(params)
        engine.compute()
        h = engine.h()
        power = [[engine.pk_lin(float(ki*h), z) * h**3 for ki in k] for z in (0., EPOCH)]
    finally:
        engine.struct_cleanup()
        engine.empty()
    if not np.all(np.isfinite(power) & (np.asarray(power) > 0)):
        raise ArithmeticError(f"Invalid CLASS spectrum for {label}, {precision}")
    metadata = {"class_version": __version__, "label": label, "precision": precision,
                "input": settings, "seconds": round(monotonic() - started, 2),
                "max_relative_z0_replay_difference": float(np.max(abs(power[0]/original - 1)))}
    stem = f"z{EPOCH}_{label}_{precision}"
    np.savetxt(out / f"pk_{stem}.csv", np.column_stack([k, *power]), delimiter=",",
               header="k_h_per_Mpc,P_z0_Mpc_over_h_cubed,P_z20_Mpc_over_h_cubed", comments="")
    (out / f"parameters_{stem}.json").write_text(json.dumps(metadata, indent=2)+"\n")
    print(f'{stem} completed in {metadata["seconds"]} s', flush=True)


def summarize(results, out, precision):
    k, ref = load_spectrum(results / "pk_0.65_fine.csv")
    _, match = load_spectrum(results / "pk_matched_fine.csv")
    index = int(np.argmax(abs(match/ref-1)))  # fixed by the original z=0 reporting grid
    power = {}
    power_today = {}
    replay = {}
    for label in LABELS:
        path = out / f"pk_z{EPOCH}_{label}_{precision}.csv"
        grid, power_today[label], power[label] = np.loadtxt(path, delimiter=",", skiprows=1).T
        if not np.array_equal(k, grid):
            raise ValueError(f"Wavenumber grid differs in {path}")
        _, original = load_spectrum(results / f"pk_{label}_{precision}.csv")
        replay[label] = float(np.max(abs(power_today[label]/original-1)))
    relative = power["matched"]/power["0.65"]
    ratio_shift = relative-power_today["matched"]/power_today["0.65"]
    result = {"z": EPOCH, "precision": precision, "preselected_k_h_Mpc": float(k[index]),
              "P_over_CDM": {label: float(arr[index]/power["cdm"][index])
                             for label, arr in power.items()},
              "delta2": {label: float(arr[index]*k[index]**3/(2*np.pi**2))
                         for label, arr in power.items()},
              "max_delta2_on_reported_grid": {
                  label: float(np.max(arr*k**3/(2*np.pi**2))) for label, arr in power.items()},
              "matched_vs_reference_percent": float(100*(relative[index]-1)),
              "matched_to_reference_change_from_z0_percentage_points": float(100*ratio_shift[index]),
              "max_abs_matched_to_reference_change_from_z0_percentage_points": float(100*np.max(abs(ratio_shift))),
              "half_power_h_Mpc": {label: half_power(k, power[label]/power["cdm"])
                                   for label in ("matched", "0.65")},
              "max_relative_z0_replay_difference": replay}
    (out / f"z{EPOCH}_summary_{precision}.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps(result, indent=2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--results", type=Path, default=Path("results"))
    parser.add_argument("--out", type=Path, default=Path("results/power_controls"))
    parser.add_argument("--labels", choices=LABELS, nargs="+", default=LABELS)
    parser.add_argument("--precision", choices=("base", "fine"), nargs="+", default=("base", "fine"))
    parser.add_argument("--stage", choices=("all", "run", "summarize"), default="all")
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    for precision in args.precision:
        if args.stage in ("all", "run"):
            for label in args.labels:
                run_spectrum(args.results, args.out, label, precision)
        if args.stage in ("all", "summarize"):
            summarize(args.results, args.out, precision)


if __name__ == "__main__":
    main()
