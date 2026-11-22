#!/usr/bin/env python3
"""Reproduce the manuscript calculations using the current Python environment."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def run(script, *args):
    print(f'Running {script} {" ".join(args)}', flush=True)
    subprocess.run([sys.executable, '-B', str(ROOT / script), *args],
                   cwd=ROOT, check=True)


def non_class():
    run('src/analyze.py', '--distances-only')
    run('src/finite_planck.py')
    run('src/finite_production.py')
    for script in ('compute_primary', 'validate_primary', 'summarize_validation'):
        run(f'application/scalar_decay/src/{script}.py')


def spectra():
    # Ten summed-species runs and two split-species convergence controls.
    for precision in ('base', 'fine'):
        run('src/class_spectra.py', '--precision', precision,
            '--labels', 'cdm', '0.40', '0.65', '0.90', 'matched')
    run('src/class_spectra.py', '--precision', 'split', '--labels', '0.40', '0.90')


def analyze():
    run('src/analyze.py')
    run('src/check_matched.py')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stage', nargs='?', default='all',
                        choices=('all', 'non-class', 'spectra', 'analyze'))
    args = parser.parse_args()
    for name in ('results', 'figures', '.cache/matplotlib'):
        (ROOT / name).mkdir(parents=True, exist_ok=True)
    os.environ.setdefault('MPLCONFIGDIR', str(ROOT / '.cache/matplotlib'))
    os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
    os.environ.setdefault('OMP_NUM_THREADS', '2')
    os.environ['PYTHONNOUSERSITE'] = '1'
    os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
    if args.stage in ('all', 'non-class'):
        non_class()
    if args.stage in ('all', 'spectra'):
        spectra()
    if args.stage in ('all', 'analyze'):
        analyze()


if __name__ == '__main__':
    main()
