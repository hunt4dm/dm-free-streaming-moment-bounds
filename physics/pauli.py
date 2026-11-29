"""Extremal occupations in units of the radius of the filled Fermi ball."""
from dataclasses import dataclass
from functools import lru_cache

import numpy as np
from scipy.optimize import brentq
from scipy.special import roots_legendre


@lru_cache(maxsize=4)
def quadrature(order):
    return roots_legendre(order)


@dataclass(frozen=True)
class Band:
    left: float
    right: float
    fraction: float

    def moment(self, order):
        if self.fraction == 0:
            return 0.
        a, b = self.left, self.right
        numerator = sum(a**j * b**(order + 2 - j) for j in range(order + 3))
        return self.fraction * 3 / (order + 3) * numerator / (a*a + a*b + b*b)

    def distance(self, scale, kernel, order=80):
        if self.fraction == 0:
            return 0.
        a, b = self.left, self.right
        nodes, weights = quadrature(order)
        x = a + (b - a) * (1 + nodes) / 2
        return self.fraction * 1.5 * np.dot(weights, x*x*kernel(scale*x)) / (a*a + a*b + b*b)


def extremizers(mean, second):
    """Return the minimizing occupied bands and the shell giving the supremum."""
    if mean < .75:
        raise ValueError('Mean below the filled-ball minimum')
    if mean == .75:
        if not np.isclose(second, .6, atol=5.e-14, rtol=0):
            raise ValueError('At the minimum mean only the filled ball is feasible')
        ball = (Band(0., 1., 1.),)
        return ball, ball

    def split(log_inverse_fraction):
        outer = np.exp(-log_inverse_fraction)
        central = -np.expm1(-log_inverse_fraction)
        core = Band(0., np.cbrt(central), central)
        outer_mean = mean if central == 0 else (
            (mean - .75) - .75 * np.expm1(4 * np.log(central) / 3)) / outer

        def shell_at(left):
            return Band(left, np.cbrt(left**3 + outer), outer)

        left = brentq(lambda x: shell_at(x).moment(1) / outer - outer_mean,
                      0., outer_mean * (1 + 1.e-12), xtol=2.e-14)
        return core, shell_at(left)

    shell = split(0.)[1]
    minimum = shell.moment(2)
    if second < minimum * (1 - 4.e-14):
        raise ValueError('Second moment below the fixed-mean minimum')
    if np.isclose(second, minimum, rtol=4.e-14, atol=0):
        return (shell,), (shell,)

    def residual(log_inverse_fraction):
        return sum(b.moment(2) for b in split(log_inverse_fraction)) - second

    high = 1.
    while residual(high) < 0:
        high *= 2
        if high > 128:
            raise ValueError('Requested moments exceed numerical range')
    root = brentq(residual, 0., high, xtol=1.e-14)
    return split(root), (shell,)


def band_bounds(bands, scale, kernel):
    return tuple(sum(b.distance(scale, kernel) for b in group) for group in bands)


def _ball_layer(q):
    return q * (15 + q * (6 + q * (2 + q * (-2 - q)))) / (10 * (1 + q)**2)


def _shell_layer(band, scale):
    a, b = band.left, band.right
    ca, cb = np.hypot(scale, a) + scale, np.hypot(scale, b) + scale
    x, y = a / ca, b / cb
    result = _ball_layer(y)
    if a == 0:
        return result
    product, total = x*y, x+y
    h2 = total**2 - product
    h3 = total * h2 - product * total
    h4 = total * h3 - product * h2
    dp = 15 + 6 * total + 2 * h2 - 2 * h3 - h4
    px = x * (15 + x * (6 + x * (2 + x * (-2 - x))))
    dx, dy = (1 + x)**2, (1 + y)**2
    diff = (dx * dp - px * (2 + total)) / (10 * dx * dy)
    ratio = a / b
    return result + a * ratio**2 / (1 + ratio + ratio**2) * diff * 2 * scale / ((1 + product) * ca * cb)


def width_envelope(mean, B):
    """Enclose the supremum over layer scales for mean in units of r_F."""
    lower, upper = extremizers(mean, B * mean**2)
    if lower == upper:
        return 0., 0.
    s = np.geomspace(.004, 1.e7, 915)
    lo = sum(b.fraction * _shell_layer(b, s) for b in lower)
    hi = _shell_layer(upper[0], s)
    peak = np.max(1 - lo / hi)
    guard = 3.e-10
    curvature = .25 + 2 / (3 * np.sqrt(3))
    step = np.max(np.diff(np.log(s)))
    between = 1 - (1 - peak - guard) * np.exp(-curvature * step**2 / 8)
    tails = max(.75 * s[0]**2, B * mean / s[-1])
    return max(0., peak - guard), min(1 - 1 / B, max(between, tails) + guard)
