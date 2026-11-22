# Dark-matter free-streaming moment bounds

Code for the manuscript’s distance bounds, finite production start, linear matter spectra and scalar-decay application. All inputs are defined in the source; a complete run requires no archived results.

## Run

Use Python 3.11 and a C/C++ compiler for CLASS. From this directory:

```sh
python3.11 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python run.py
```

Alternatively, run these stages in order:

```sh
.venv/bin/python run.py non-class  # Figures 1–2 and scalar decay
.venv/bin/python run.py spectra   # Twelve CLASS runs; potentially several hours
.venv/bin/python run.py analyze   # Figure 3, table and matched-spectrum checks
```

The driver uses the current interpreter, defaults to two OpenMP threads and one OpenBLAS thread, and replaces generated outputs on reruns.

## Outputs

`figures/{distances,finite_production,linear_power}.{pdf,png}` contains Figures 1–3. `results/benchmarks.csv`, `summary.json` and `matched_path.json` contain the table and spectral comparisons; the same directory holds raw spectra, backgrounds and finite-start results. `application/scalar_decay/results/` contains `primary_results.json`, `absolute_psd.csv`, `production_history.csv`, `validation.json` and `validation_summary.json`.

## Packages and sources

Exact versions are pinned in `requirements.txt`.

| Package | Official project | Original software paper |
| --- | --- | --- |
| NumPy 2.4.1 | [NumPy](https://numpy.org/) | [Harris et al.](https://doi.org/10.1038/s41586-020-2649-2) |
| SciPy 1.16.3 | [SciPy](https://scipy.org/) | [Virtanen et al.](https://doi.org/10.1038/s41592-019-0686-2) |
| Matplotlib 3.10.8 | [Matplotlib](https://matplotlib.org/) | [Hunter](https://doi.org/10.1109/MCSE.2007.55) |
| classy 3.4.3.0 | [CLASS 3.4.3](https://github.com/lesgourg/class_public) | [CLASS II](https://arxiv.org/abs/1104.2933), [CLASS IV](https://arxiv.org/abs/1104.2935) |

The reference expansion follows [Planck 2018 VI](https://arxiv.org/abs/1807.06209); scalar-decay conventions follow [Heeck & Teresi](https://arxiv.org/abs/1706.09909) and [Decant et al.](https://arxiv.org/abs/2111.09321). Scalar results assume an equilibrium Bose–Einstein parent, dilute daughters and constant production-era degrees of freedom, with common post-production paths evaluated in the prescribed reference expansion; they do not include a new scalar-decay perturbation spectrum.
