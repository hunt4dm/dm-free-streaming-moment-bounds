#!/usr/bin/env python3
"""Reproduce the manuscript's five figures and benchmark table."""
import argparse
import csv
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
RESULTS = Path("results")
FIGURES = Path("figures")
SCALAR_RESULTS = Path("application/scalar_decay/results")
SCALAR_SRC = Path("application/scalar_decay/src")
SCALAR_CLASS = SCALAR_SRC / "run_scalar.py"


def run(script, *args):
    command = [str(script), *map(str, args)]
    print("Running", *command, flush=True)
    subprocess.run([sys.executable, "-B", *command], cwd=ROOT, check=True)


def print_table(results):
    with (ROOT / results / "benchmarks.csv").open(newline="") as file:
        rows = [(f"w={float(row['w']):.2f}", float(row["today_Mpc"]), float(row["k_half_h_Mpc"]))
                for row in csv.DictReader(file)]
    matched = json.loads((ROOT / results / "matched_path.json").read_text())
    rows.append(("matched", matched["shared_today_Mpc"], matched["precision"]["fine"]["matched_k_half_h_Mpc"]))
    print("\nTable I\nDistribution   Mean path [Mpc]   Half-power k [h/Mpc]")
    for label, distance, wavenumber in rows:
        print(f"{label:<12}   {distance:>15.4f}   {wavenumber:>20.1f}")


def figures():
    data = Path("data")
    for name in ("distances", "finite_production"):
        run(f"src/plot_{name}.py", "--data-dir", data / "results", "--output", FIGURES / f"{name}.pdf")
    run("src/plot_power_epochs.py", "--table", data / "power_figure/linear_power_data.csv",
        "--pdf", FIGURES / "linear_power.pdf")
    run("src/plot_scalar_decay.py", "--data-dir", data / "scalar_figure", "--output", FIGURES / "scalar_decay.pdf")
    run("src/plot_scalar_power.py", data / "scalar-class/results/transfer_fine.csv", FIGURES / "scalar_power.pdf")
    print_table(data / "results")


def non_class():
    run("src/analyze.py", "--distances-only")
    run("src/finite_planck.py")
    run("src/finite_production.py")
    run("src/equality_bounds.py", "--output", RESULTS / "equality_bounds.json")
    for script in ("compute_primary.py", "validate_primary.py", "summarize_validation.py"):
        run(SCALAR_SRC / script)
    run("src/plot_scalar_decay.py", "--source", SCALAR_RESULTS, "--output", FIGURES / "scalar_decay.pdf")


def spectra():
    for precision in ("base", "fine"):
        run("src/class_spectra.py", "--precision", precision,
            "--labels", "cdm", "0.40", "0.65", "0.90", "matched")
    run("src/class_spectra.py", "--precision", "split", "--labels", "0.40", "0.90")
    run("src/high_redshift.py", "--precision", "fine", "--stage", "run")
    if not (ROOT / SCALAR_RESULTS / "absolute_psd.csv").is_file():
        run(SCALAR_SRC / "compute_primary.py")
    run(SCALAR_CLASS, "prepare")
    for model in ("cdm", "scalar"):
        run(SCALAR_CLASS, "run", model, "fine")


def analyze():
    run("src/analyze.py")
    run("src/check_matched.py")
    run("src/high_redshift.py", "--precision", "fine", "--stage", "summarize")
    run("src/plot_power_epochs.py", "--results", RESULTS, "--high-z", RESULTS / "power_controls",
        "--pdf", FIGURES / "linear_power.pdf", "--png", FIGURES / "linear_power.png")
    run(SCALAR_CLASS, "summarize")
    run("src/plot_scalar_power.py", SCALAR_RESULTS / "transfer_fine.csv", FIGURES / "scalar_power.pdf")
    print_table(RESULTS)


def controls():
    run("src/high_redshift.py", "--precision", "base")
    run("src/power_controls.py")
    run("src/momentum_nodes.py")
    for model in ("cdm", "scalar"):
        run(SCALAR_CLASS, "run", model, "base")
    run(SCALAR_CLASS, "summarize", "--tiers", "base", "fine")


def main():
    stages = {"figures": figures, "non-class": non_class, "spectra": spectra,
              "analyze": analyze, "controls": controls}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", nargs="?", default="all", choices=("all", *stages))
    args = parser.parse_args()
    (ROOT / FIGURES).mkdir(exist_ok=True)
    (ROOT / ".cache/matplotlib").mkdir(parents=True, exist_ok=True)
    os.environ.setdefault("MPLCONFIGDIR", str(ROOT / ".cache/matplotlib"))
    os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
    os.environ.setdefault("OMP_NUM_THREADS", "2")
    os.environ["PYTHONNOUSERSITE"] = "1"
    os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
    if args.stage != "figures":
        (ROOT / RESULTS).mkdir(exist_ok=True)
    if args.stage == "all":
        for stage in (non_class, spectra, analyze):
            stage()
    else:
        stages[args.stage]()


if __name__ == "__main__":
    main()
