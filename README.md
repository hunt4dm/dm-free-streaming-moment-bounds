# Free-streaming distance bounds and Lyman-α forest mass limits for nonthermal dark matter

[arXiv:2611.39525](https://arxiv.org/abs/2611.39525)

## Distance bounds and mass limits

In a Python 3.11 virtual environment, run:

```sh
python -m pip install -r requirements.txt
python -m physics.bounds moments --mean 2.4e-8 --B 1.3 --fermion-mass 3.31
python -m physics.bounds decay --bodies 3 --particle fermion --history powerlaw
python mass_limits.py
```

Distances are in Mpc and masses in keV. `mass_limits.py` integrates the stored gas-marginalized likelihoods for both temperature histories and reports one-sided 95% credible lower mass limits. The default prior is uniform in inverse mass. Use `--prior xi` for the alternative prior or `--grids grids/reionization` for the variable reionization redshift.

## Recompute the flux likelihood

On Linux or macOS with a C++17 compiler, run the thermal example below. Replace `thermal` with `two_scalar`, `two_fermion`, `three_scalar`, or `three_fermion` for a decay model.

```sh
python -m pip install -r requirements-forest.txt
python -m forest.run fetch --work run
python -m forest.run gas --work run
python -m forest.run spectra thermal --work run
python -m forest.run score thermal --work run
python mass_limits.py --grids run/likelihood/baseline --channel thermal
```

The calculation uses [CLASS](https://github.com/lesgourg/class_public), the [HIRES/MIKE flux measurements](https://doi.org/10.1103/PhysRevD.88.043502), and the [Lyman-ABGD likelihood](https://doi.org/10.1088/1475-7516/2022/10/032). The fetch command retrieves the [public simulation and observational inputs](https://github.com/brinckmann/montepython_public/tree/3.6/data/Lya_grid).

## Lean proofs

Build the distance-bound proofs with [Lean and Lake](https://lean-lang.org/install/):

```sh
cd lean
lake update
lake exe cache get
lake build
```
