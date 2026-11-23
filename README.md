# Sharp moment bounds on the free-streaming distance of nonthermal dark matter

This repository contains the numerical calculations and plotting data for the paper. The five figures cover moment bounds, a finite production start, linear matter power for matched-moment relics, and the spectrum, mean path and linear matter power of a scalar-decay model.

## Replot the five figures and display Table I

Use Python 3.11. From the repository root, create a virtual environment and install the plotting packages.

```sh
python3.11 -m venv .venv
.venv/bin/python -m pip install numpy==2.4.1 scipy==1.16.3 matplotlib==3.10.8
.venv/bin/python run.py figures
```

This takes the published tables in `data/`, writes five PDFs to `figures/`, and prints the four rows of Table I. Wavenumbers use `h/Mpc`, linear matter powers use `(Mpc/h)^3`, and comoving paths use Mpc.

| Manuscript item | Files relative to `data/` |
| --- | --- |
| Figure 1, distance interval and spectra | `results/distance_envelope.csv`, `results/distribution_curves.csv`, `results/benchmarks.csv` |
| Figure 2, delayed production | `results/finite_production.csv`, `results/finite_production.json` |
| Figure 3, multiscale power at redshifts 0 and 20 | `power_figure/linear_power_data.csv` |
| Figure 4, scalar-decay spectrum and trajectories | `scalar_figure/scalar_spectrum.csv`, `scalar_figure/scalar_paths.csv`, `scalar_figure/scalar_summary.json` |
| Figure 5, scalar-decay power at redshifts 0 and 20 | `scalar-class/results/transfer_fine.csv` |
| Table I, benchmark paths and half-power wavenumbers | `results/benchmarks.csv` (three two-component spectra), `results/matched_path.json` (matched mixture) |

## Recompute from physical inputs

Install the pinned CLASS Python wrapper using a C/C++ compiler. The following command recomputes the published figures and Table I from the distribution and cosmology parameters in the source. The full perturbation runs can take several hours.

```sh
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python run.py
```

The same calculation can be run in three stages, in order.

| Command | Calculation |
| --- | --- |
| `python run.py non-class` | Reference distances to equality and today, finite-start optimization, and scalar-decay production, dilution and path bounds. Produces Figures 1, 2 and 4. |
| `python run.py spectra` | Twelve present-day CLASS runs for the multiscale and cold models, three fine runs for the high-redshift matched pair and cold reference, and two fine scalar-decay and cold-reference runs. Each high-redshift run evaluates both epochs. |
| `python run.py analyze` | Computes benchmark cutoffs, compares matched paths, summarizes the scalar transfer function, and renders Figures 1, 3 and 5. |

After these stages, `python run.py controls` reproduces the additional resolution, trace-CDM and fluid-closure comparisons and records CLASS's automatic momentum-node counts. Use the virtual environment's Python for every stage. The driver defaults to two OpenMP threads and one OpenBLAS thread, and honors existing thread settings.

Generated benchmark spectra, expansion histories, solver parameters and summary tables are written to `results/`, including `results/power_controls/`. The decay source, final occupation, scalar CLASS spectra and ratios are written to `application/scalar_decay/results/`. The scalar forward calculation uses the one-state occupation in `absolute_psd.csv` and an epoch-matched CDM reference. Re-running a stage replaces its generated outputs.

## Software and physical inputs

| Package | Official project | Software paper |
| --- | --- | --- |
| NumPy 2.4.1 | [NumPy](https://numpy.org/) | [Harris et al.](https://doi.org/10.1038/s41586-020-2649-2) |
| SciPy 1.16.3 | [SciPy](https://scipy.org/) | [Virtanen et al.](https://doi.org/10.1038/s41592-019-0686-2) |
| Matplotlib 3.10.8 | [Matplotlib](https://matplotlib.org/) | [Hunter](https://doi.org/10.1109/MCSE.2007.55) |
| classy 3.4.3.0 | [CLASS v3.4.3](https://github.com/lesgourg/class_public/tree/v3.4.3) | [CLASS II](https://arxiv.org/abs/1104.2933), [CLASS IV](https://arxiv.org/abs/1104.2935) |

The reference expansion follows Planck 2018. The scalar-decay calculation assumes an equilibrium Bose–Einstein parent, dilute daughters and constant production-era degrees of freedom. [Planck 2018 VI](https://arxiv.org/abs/1807.06209) · [Heeck & Teresi](https://arxiv.org/abs/1706.09909) · [Decant et al.](https://arxiv.org/abs/2111.09321)
