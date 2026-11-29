"""Abundance-matched decay spectra in a Maxwell-Boltzmann bath."""
from functools import lru_cache

import numpy as np
from scipy.optimize import brentq
from scipy.special import erfcx, roots_legendre, zeta

NUMBER_SCALE = 1.5 * zeta(3) * 0.12 * 94.1 / 1000 * 2 * (4 / 11) / (3.91 / 106.75)


@lru_cache(maxsize=1)
def recoil_rule():
    nodes, weights = roots_legendre(24)
    edges = (0., .0001, .003, .04, .25, 1., 4., 12., 35., 75.)
    intervals = list(zip(edges, edges[1:]))
    v = np.concatenate([a + (b - a) * (1 + nodes) / 2 for a, b in intervals])
    w = np.concatenate([weights * (b - a) / 2 for a, b in intervals])
    return v, w


def log_injection(q, rho, bodies):
    """Log of the dilute occupation shape, up to a q-independent constant."""
    delta = 1 - rho**2
    a = q / delta
    if bodies == 2:
        return -0.5 * np.log(q) - a
    if rho == 0:
        return np.log(erfcx(np.sqrt(q))) - q - np.log(q)

    v, weights = recoil_rule()
    sqrt_a = np.sqrt(a)[..., None]
    u = v / (1 + sqrt_a)
    t = u * (u + 2 * sqrt_a)
    integrand = np.exp(-t) * delta * t / (t + rho**2 * a[..., None])
    integral = np.sum(weights * integrand, axis=-1) / (1 + np.sqrt(a))
    return -a - np.log(q) + np.log(integral * 2 / np.sqrt(np.pi))


class Decay:
    """Dimensionless momentum q=p/T during production; masses are in keV."""

    def __init__(self, rho, bodies, statistics, states=None, points=1201):
        if statistics not in ('fermion', 'boson') or bodies not in (2, 3):
            raise ValueError((bodies, statistics))
        if not 0 <= rho < 1 or points < 3 or points % 2 != 1:
            raise ValueError((rho, points))

        self.rho, self.bodies, self.statistics = rho, bodies, statistics
        self.states = states if states is not None else (2 if statistics == 'fermion' else 1)
        if self.states <= 0:
            raise ValueError('The number of internal states must be positive')
        self.delta = 1 - rho**2
        self.number_scale = NUMBER_SCALE / self.states
        self.equilibrium_integral = (1.5 if statistics == 'fermion' else 2.) * zeta(3)
        self.min_mass = self.number_scale / self.equilibrium_integral
        self.q = np.geomspace(self.delta * 1e-9, 110., points)
        weights = np.ones(points)
        weights[1:-1:2] = 4
        weights[2:-1:2] = 2
        self.weights = weights * np.log(self.q[-1] / self.q[0]) / (3 * (points - 1)) * self.q**3
        self.eq, self.logratio = self._factors(self.q)

    def _factors(self, q):
        denominator = 1 + np.exp(-q) if self.statistics == 'fermion' else -np.expm1(-q)
        equilibrium = np.exp(-q) / denominator
        log_ratio = log_injection(q, self.rho, self.bodies) + q + np.log(denominator)
        return equilibrium, log_ratio

    def occupation(self, log_amplitude, q=None):
        if q is None:
            equilibrium, log_ratio = self.eq, self.logratio
        else:
            q = np.asarray(q, dtype=float)
            if np.any(q <= 0):
                raise ValueError('q must be positive')
            equilibrium, log_ratio = self._factors(q)
        optical_depth = np.exp(np.minimum(log_amplitude + log_ratio, 7.))
        return -equilibrium * np.expm1(-optical_depth)

    @lru_cache(maxsize=512)
    def normalization(self, mass_kev):
        if not mass_kev > self.min_mass:
            raise ValueError(f'Mass must exceed the equilibrium floor {self.min_mass:.6g} keV')
        target = self.number_scale / mass_kev

        def residual(log_amplitude):
            return self.weights @ self.occupation(log_amplitude) - target

        return brentq(residual, -85., 700., xtol=5.e-13)

    def produce(self, mass_kev, q=None):
        return self.occupation(self.normalization(float(mass_kev)), q)

    @lru_cache(maxsize=512)
    def moments(self, mass_kev):
        weights = self.weights * self.produce(mass_kev)
        return weights @ self.q / weights.sum(), weights @ (self.q**2) / weights.sum()
