"""Reference expansion and free-streaming kernel to matter-radiation equality."""
from functools import lru_cache

import numpy as np
from scipy.integrate import quad
from scipy.interpolate import CubicSpline, PchipInterpolator
from scipy.optimize import brentq
from scipy.special import roots_laguerre, roots_legendre

H, OMB, OMDM = .6736, .02237, .1200
TCMB, NEFF, T_NU, M_NU = 2.7255, 3.046, .71611, .06
N_UR = NEFF - (T_NU / (4 / 11)**(1 / 3))**4
C = 299792.458  # km/s
MPC_METERS, G_SI = 3.085677581282e22, 6.67428e-11
KB_SI, H_PLANCK_SI, EV_SI = 1.3806504e-23, 6.62606896e-34, 1.602176487e-19
KB = KB_SI / EV_SI
RHO_GAMMA = 8 * np.pi**5 * (KB_SI * TCMB)**4 / (15 * H_PLANCK_SI**3 * (C * 1000)**5)
RHO_CRIT = 3 * (100e3 * H / MPC_METERS)**2 / (8 * np.pi * G_SI)
OG = RHO_GAMMA / RHO_CRIT
OUR = OG * (7 / 8) * (4 / 11)**(4 / 3) * N_UR
ONU_REL = OG * (7 / 8) * T_NU**4
OBC = (OMB + OMDM) / H**2
NU_M_OVER_T = M_NU / (KB * TCMB * T_NU)
FD_Q, FD_W = roots_laguerre(96)
FD_W = FD_W * FD_Q**2 / (1 + np.exp(-FD_Q)) / (7 * np.pi**4 / 120)


def scaled_neutrino(a, pressure=False):
    """a^4 times the neutrino energy density or three times its pressure, in critical-density units."""
    energy = np.hypot(np.asarray(a)[..., None] * NU_M_OVER_T, FD_Q)
    integrand = FD_Q**2 / energy if pressure else energy
    return ONU_REL * (integrand @ FD_W)


OL = 1 - (OG + OUR + scaled_neutrino(1.) + OBC)


def scaled_total(a):
    a = np.asarray(a)
    return OG + OUR + scaled_neutrino(a) + OBC * a + OL * a**4


def equality_difference(a):
    return OBC * a + scaled_neutrino(a) - 2 * scaled_neutrino(a, pressure=True) - OG - OUR


AEQ = brentq(equality_difference, 1.e-4, 1.e-3, xtol=1.e-15)
LOG_A = np.linspace(np.log(1.e-15), 0., 3201)
LOG_TOTAL = CubicSpline(LOG_A, np.log(scaled_total(np.exp(LOG_A))))


def direct_kernel(r):
    r = np.asarray(r, dtype=float)
    if np.any(r < 0) or np.any(~np.isfinite(r)):
        raise ValueError('Momentum per unit mass must be finite and nonnegative')
    positive = r > 0
    result = np.zeros_like(r)
    if np.any(positive):
        momentum = r[positive]
        nodes, weights = roots_legendre(96)
        u = np.arcsinh(AEQ / momentum) / 2
        a = momentum[:, None] * np.sinh(u[:, None] * (1 + nodes))
        inverse_root = np.exp(-.5 * LOG_TOTAL(np.log(np.maximum(a, 1.e-15))))
        result[positive] = C / (100 * H) * momentum * u * (inverse_root @ weights)
    return result[()] if r.ndim == 0 else result


@lru_cache(maxsize=1)
def make_kernel():
    log_r = np.linspace(-61., 0., 9701)
    spline = PchipInterpolator(log_r, np.log(direct_kernel(np.exp(log_r))), extrapolate=False)

    def kernel(r):
        r = np.asarray(r, dtype=float)
        interior = (r >= np.exp(log_r[0])) & (r <= 1.)
        values = np.empty_like(r)
        values[interior] = np.exp(spline(np.log(r[interior])))
        if np.any(~interior):
            values[~interior] = direct_kernel(r[~interior])
        return values[()] if r.ndim == 0 else values

    return kernel


@lru_cache(maxsize=1)
def effective_scale():
    radiation = scaled_total(0.)
    correction = quad(lambda log_a: np.sqrt(radiation / scaled_total(np.exp(log_a))) - 1,
                      -51., np.log(AEQ), epsabs=1.e-13)[0]
    return AEQ * np.exp(correction)
