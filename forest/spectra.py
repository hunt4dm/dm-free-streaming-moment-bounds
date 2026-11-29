"""CLASS anchors and interpolated spectra for the HIRES/MIKE likelihood."""
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np
from scipy.interpolate import PchipInterpolator
from scipy.optimize import brentq

from physics.production import Decay
from .evaluate import save_npz_atomic
from .interpolation import DecayMesh, ThermalCurve

CHANNELS = ('thermal', 'two_scalar', 'two_fermion', 'three_scalar', 'three_fermion')
SCALES = {
    'two_scalar': (.23, .55, 1.15, 1.85, 2.65, 4., 7.5, 22., 105.),
    'two_fermion': (.24, .57, 1.2, 2., 2.9, 5., 11., 35., 110.),
    'three_scalar': (.31, .65, 1.15, 1.85, 2.65, 4., 7.5, 22., 105.),
    'three_fermion': (.32, .67, 1.3, 2.7, 5.5, 12., 34., 110.),
}
THERMAL_MASSES = np.array([.75, 1.3, 2.1, 2.7, 3.25, 3.4, 3.5, 3.75, 5.3, 6.8, 8.8, 18.])
K = np.geomspace(.01, 200., 500)
H = .6736
OMEGA_DM = .1200


@lru_cache(maxsize=64)
def family(channel, rho):
    bodies, species = channel.split('_')
    return Decay(rho, 2 if bodies == 'two' else 3, 'boson' if species == 'scalar' else 'fermion')


@lru_cache(maxsize=64)
def fermion_mass_map(rho):
    masses = np.geomspace(.55, 1.e6, 155)
    spectrum = family('three_fermion', rho)
    scales = [m / np.sqrt(spectrum.moments(m)[1]) for m in masses]
    return (PchipInterpolator(np.log(masses), np.log(scales)),
            PchipInterpolator(np.log(scales), np.log(masses)))


def velocity_scale(channel, rho, mass):
    if np.isinf(mass):
        return np.inf
    if channel == 'three_fermion':
        return np.exp(fermion_mass_map(rho)[0](np.log(mass)))
    return mass / np.sqrt(family(channel, rho).moments(mass)[1])


def anchor_mass(channel, rho, scale):
    if channel == 'three_fermion':
        return np.exp(fermion_mass_map(rho)[1](np.log(scale)))
    model = family(channel, rho)
    low = {'three_scalar': 1.08 * model.min_mass, 'two_scalar': .176, 'two_fermion': .20}[channel]
    return brentq(lambda m: velocity_scale(channel, rho, m) - scale, low, max(10., scale * 9.), xtol=2e-11)


def high_resolution(channel, rho, scale):
    if channel == 'two_scalar':
        return (rho >= .83 and scale <= 1.15) or (rho >= .88 and scale <= 2.65)
    if channel == 'two_fermion':
        return (rho >= .805 and scale <= 1.3) or (rho >= .865 and scale <= 2.9)
    if channel == 'three_scalar':
        return (rho >= .835 and scale <= 1.85) or (rho >= .87 and scale <= 2.65)
    return False


def class_power(channel, rho=0., mass=0., scale=0.):
    from classy import Class

    neutrino_temperature = .71611
    settings = dict(h=H, omega_b=.02237, omega_cdm=OMEGA_DM, T_cmb=2.7255,
                    N_ur=3.046 - (neutrino_temperature / (4/11)**(1/3))**4,
                    A_s=np.exp(3.044)*1e-10, n_s=.9649, tau_reio=.0544, YHe=.2454,
                    gauge='synchronous', N_ncdm=1, m_ncdm='0.06', T_ncdm=str(neutrino_temperature),
                    output='mPk', z_max_pk=5.5, ncdm_fluid_approximation=3, l_max_ncdm=24,
                    tol_ncdm_synchronous=2e-4, tol_ncdm_bg=1e-7, k_per_decade_for_pk=13)
    settings['P_k_max_h/Mpc'] = 205.
    if channel != 'thermal':
        settings.update(ncdm_fluid_approximation=2, ncdm_fluid_trigger_tau_over_tau_k=6500.,
                        l_max_ncdm=16, ncdm_quadrature_strategy='1', ncdm_N_momentum_bins='6')

    with TemporaryDirectory() as directory:
        if mass:
            floor = 1e-10 * H**2
            settings.update(omega_cdm=floor, N_ncdm=2, omega_ncdm=f'0,{OMEGA_DM-floor}',
                            m_ncdm=f'0.06,{1000*mass:.8f}')
            if channel == 'thermal':
                temp = (4/11)**(1/3) * (94.1 * OMEGA_DM / (1000*mass))**(1/3)
            else:
                model = family(channel, rho)
                fine = high_resolution(channel, rho, scale)
                if channel == 'three_fermion':
                    unit = (1 - rho**2) / 4
                    q_phys = np.geomspace(1e-8 * max(1-rho**2, .005), 110., 1201)
                    q = q_phys / unit
                    occupancy = model.produce(mass, q_phys)
                else:
                    unit = np.sqrt(model.moments(mass)[1]) / (8. if fine else 3.)
                    q = np.geomspace(1e-7, 320. if fine else 140., 2401 if fine else 1201)
                    occupancy = model.produce(mass, q * unit)
                temp = unit * (3.91 / 106.75)**(1/3)
                table = Path(directory)/'distribution.dat'
                tabulated = occupancy/occupancy.max()
                if channel != 'three_fermion':
                    tabulated = np.maximum(tabulated, 1e-280)
                np.savetxt(table, np.column_stack((q, tabulated)), fmt='%.16e')
                bins = 22
                if fine:
                    bins = 80 if scale <= (.60 if channel == 'two_fermion' else .55) else 52
                settings.update(use_ncdm_psd_files='0,1', ncdm_psd_filenames=str(table),
                                ncdm_quadrature_strategy='1,1', ncdm_N_momentum_bins=f'6,{bins}')
            settings['T_ncdm'] = f'{neutrino_temperature},{temp}'

        solver = Class()
        try:
            solver.set(settings)
            solver.compute()
            power = np.array([solver.pk_lin(k*H, 0)*H**3 for k in K])
            pivot = .009 * solver.Hubble(3) * 299792.458 / 4
            aux = np.array([solver.sigma8(), solver.pk_tilt(pivot, 3),
                            solver.get_current_derived_parameters(['z_reio'])['z_reio']])
        finally:
            solver.struct_cleanup()
            solver.empty()
    if not np.all((power > 0) & np.isfinite(power)) or not np.isfinite(aux).all():
        raise ValueError('Invalid CLASS spectrum')
    return power, aux


def node(folder, channel, rho=0., mass=0., scale=0.):
    name = f'{channel}_r{rho:g}_m{mass:.12g}.npz'
    folder.mkdir(parents=True, exist_ok=True)
    path = folder/name
    if not path.exists():
        print(f'CLASS {channel}, ratio {rho:g}, mass {mass:g} keV', flush=True)
        power, aux = class_power(channel, rho, mass, scale)
        save_npz_atomic(path, P=power, aux=aux)
    with np.load(path) as data:
        return data['P'], data['aux']


def build_mesh(channel, folder):
    cold_power, cold_aux = node(folder, 'thermal')
    if channel == 'thermal':
        pairs = [node(folder, 'thermal', mass=m) for m in THERMAL_MASSES]
        power, aux = map(np.array, zip(*pairs))
        return ThermalCurve(K, THERMAL_MASSES, np.sqrt(power / cold_power), aux, cold_aux, 1.15)

    ratios = np.array((0., .4, .68, .82, .9) if channel == 'three_fermion' else
                      (0., .5, .72, .84, .875, .9))
    scales = np.array(SCALES[channel])
    matched_cold, matched_aux = node(folder, 'cold_decay')
    transfers, aux = [], []
    for rho in ratios:
        r = float(rho)
        powers, other = [], []
        for scale in scales:
            mass = anchor_mass(channel, r, float(scale))
            pk, values = node(folder, channel, r, mass, scale)
            powers.append(np.sqrt(pk/matched_cold))
            other.append(cold_aux + (values - matched_aux))
        transfers.append(powers)
        aux.append(other)
    return DecayMesh(K, ratios, scales, np.array(transfers), np.array(aux), cold_aux)


def prepare(channel, work, variation):
    design = Path(__file__).resolve().parents[1]/'grids'/variation/(channel+'.npz')
    with np.load(design) as nodes:
        mass, rho = nodes['mass_keV'], nodes['rho']
    mesh = build_mesh(channel, work/'anchors')
    if channel == 'thermal':
        values = [mesh.eval(m) for m in mass]
    else:
        values = [mesh.by_scale(r, velocity_scale(channel, float(r), float(m))) for r,m in zip(rho,mass)]
    transfer, aux = map(np.array, zip(*values))
    out = work/'spectra'/variation
    out.mkdir(parents=True, exist_ok=True)
    save_npz_atomic(out/(channel+'.npz'), k=K, mass_keV=mass, rho=rho, T=transfer, aux=aux)
