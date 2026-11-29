"""Recompute the model spectra and gas-marginalized flux likelihoods."""
import argparse
import hashlib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
from urllib.request import urlopen
from shutil import copyfileobj

import numpy as np

from .evaluate import ForestLikelihood, identical_cold_rows, save_npz_atomic
from .gas import ForestGrid, HISTORY_NAMES, prepare_one, train_proposal
from .spectra import CHANNELS, prepare

UPSTREAM = 'https://raw.githubusercontent.com/brinckmann/montepython_public/3.6/'
SOURCES = {
    'abgd_reference.py': 'montepython/likelihoods/Lya_abgd/__init__.py',
    'abgd_settings.data': 'montepython/likelihoods/Lya_abgd/Lya_abgd.data',
}


def sha256(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def fetch_grid(folder):
    def fetch(line):
        expected, name = line.split()
        target = folder / name
        if target.is_file() and sha256(target) == expected:
            return
        target.parent.mkdir(parents=True, exist_ok=True)
        source = UPSTREAM + SOURCES.get(name, 'data/' + name)
        with TemporaryDirectory(dir=target.parent) as temporary:
            local = Path(temporary) / 'download'
            with urlopen(source, timeout=180) as reply, local.open('wb') as stream:
                copyfileobj(reply, stream)
            if sha256(local) != expected:
                raise ValueError(f'Upstream digest mismatch for {name}')
            local.replace(target)

    manifest = Path(__file__).with_name('upstream.sha256')
    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(fetch, manifest.read_text().splitlines()))


def gas_samples(work, variation):
    folder = work/'gas'/variation
    folder.mkdir(parents=True, exist_ok=True)
    free = variation == 'reionization'
    grid = ForestGrid(work/'grid', free)
    for history in HISTORY_NAMES:
        file = folder/(history + '_proposal.npz')
        if not file.exists():
            train_proposal(grid, history, file, power=17 if free else 16)
        with np.load(file) as p:
            proposal = dict(p)
        for rep in range(50 if free else 0, 56 if free else 6):
            output = folder/f'{history}_{rep}.npz'
            if not output.exists():
                prepare_one(grid, history, 18 if free else 16, 13, rep, output, proposal)


def score(channel, work, variation, methods):
    folder = work/'likelihood'/variation
    folder.mkdir(parents=True, exist_ok=True)
    with np.load(work/'spectra'/variation/(channel+'.npz')) as data:
        k, mass, rho, transfer, aux = (data[key] for key in ('k','mass_keV','rho','T','aux'))
    calc = ForestLikelihood(work/'grid', work/'gas'/variation)
    duplicate = identical_cold_rows(mass, transfer, aux)
    mask = np.ones(len(mass), dtype=bool)
    mask[duplicate] = False
    unique = np.flatnonzero(mask)
    indices = unique[np.argsort(aux[unique,1],kind='stable')]
    results = np.empty((len(mass), len(calc.histories), len(methods), calc.reps))
    chunks = work/'checkpoints'/variation/channel/'_'.join(methods)
    chunks.mkdir(parents=True, exist_ok=True)
    for start in range(0, len(indices), 64):
        rows = indices[start:start+64]
        results[rows] = calc.cached_evaluate(chunks/f'{start}.npz', rows, k, transfer[rows], aux[rows], methods)
    if len(duplicate):
        results[duplicate] = results[np.flatnonzero(np.isposinf(mass))[0]]
    save_npz_atomic(folder/(channel+'.npz'), mass_keV=mass, rho=rho, methods=methods,
                    history=calc.histories, logL=results)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    actions = cli.add_subparsers(dest='action', required=True)
    for action in ('fetch', 'gas', 'spectra', 'score'):
        p = actions.add_parser(action)
        p.add_argument('--work', type=Path, required=True, help='Run directory')
        if action in ('spectra', 'score'):
            p.add_argument('channel', choices=CHANNELS)
        if action != 'fetch':
            p.add_argument('--reionization', action='store_true', help='Vary the effective reionization redshift')
        if action == 'score':
            p.add_argument('--methods', nargs='+', choices=['bounded','distance','regularized'])
    args = cli.parse_args()
    if args.action == 'fetch':
        return fetch_grid(args.work/'grid')
    variation = 'reionization' if args.reionization else 'baseline'
    if args.action == 'spectra':
        prepare(args.channel, args.work, variation)
    elif args.action == 'gas':
        gas_samples(args.work, variation)
    else:
        methods = args.methods or (['bounded'] if args.reionization else ['bounded','distance','regularized'])
        score(args.channel, args.work, variation, methods)


if __name__ == '__main__':
    main()
