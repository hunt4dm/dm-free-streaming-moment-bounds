"""Record the automatic momentum quadrature actually selected by CLASS.

python src/momentum_nodes.py --results results --out results/power_controls/q_nodes.csv
"""
import argparse
import csv
import json
from pathlib import Path
import re
import subprocess
import sys


def report_nodes(settings_path):
    from classy import Class
    settings = json.loads(settings_path.read_text())["input"]
    if "ncdm_psd_filenames" in settings:
        paths = [str((settings_path.parent / name).resolve())
                 for name in settings["ncdm_psd_filenames"].split(",")]
        settings["ncdm_psd_filenames"] = ",".join(paths)
    settings["background_verbose"] = 1
    engine = Class()
    try:
        engine.set(settings)
        engine.compute(["background"])
    finally:
        engine.struct_cleanup()
        engine.empty()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--results", type=Path, default=Path("results"))
    parser.add_argument("--out", type=Path, default=Path("results/power_controls/q_nodes.csv"))
    parser.add_argument("--show", type=Path, help="Print CLASS background diagnostics for one input record")
    args = parser.parse_args()
    if args.show:
        report_nodes(args.show)
        return
    args.out.parent.mkdir(parents=True, exist_ok=True)
    rows = []
    for tier in ("base", "fine", "split"):
        labels = ("0.40", "0.90") if tier == "split" else ("cdm", "0.40", "0.65", "0.90", "matched")
        for label in labels:
            path = args.results / f"parameters_{label}_{tier}.json"
            # Start a fresh interpreter to capture both Python and CLASS C stdio.
            task = subprocess.run([sys.executable, "-B", __file__, "--show", str(path)],
                                  capture_output=True, text=True, check=True)
            fields = re.findall(
                r"ncdm species i=(\d+) sampled with (\d+) \(resp\. (\d+)\) points "
                r"for purpose of background \(resp\. perturbation\) integration",
                task.stdout)
            count = json.loads(path.read_text())["input"]["N_ncdm"]
            if len(fields) != count:
                raise ValueError(f"Missing CLASS quadrature counts in {path}")
            rows.extend((tier, label, species, background, perturbations)
                        for species, background, perturbations in fields)
    with args.out.open("w", newline="") as output:
        writer = csv.writer(output)
        writer.writerow(("precision", "model", "class_species_1based", "background_nodes", "perturbation_nodes"))
        writer.writerows(rows)


if __name__ == "__main__":
    main()
