"""Sharp distance bounds for the 5 keV benchmark at equality and today.

The result can be written as JSON or displayed on standard output.
"""
import argparse
import json
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import roots_legendre


def scale_in_cold_log(model, end):
    radiation = float(model.scaled_total(0.0))

    def logarithmic_correction(a):
        total = float(model.scaled_total(a))
        return (radiation - total) / (a * np.sqrt(total) * (np.sqrt(total) + np.sqrt(radiation)))

    breaks = [model.AEQ] if end > model.AEQ else []
    shift, _ = quad(logarithmic_correction, 0.0, end, points=breaks,
                    epsabs=1.e-11, epsrel=1.e-11)
    return float(end * np.exp(shift))


def delayed_bounds(model, end, order):
    # Differentiation and root finding are in the dimensionless momentum r/mu.
    # Use the exact thermal integral at the nodes, independently of model.kernel's spline.
    nodes, weights = roots_legendre(order)
    z_max = np.log(end / model.MU)
    z = (nodes + 1) * z_max / 2
    a = model.MU * np.exp(z)
    weights *= z_max / 2 * model.MU * model.C / (100 * model.H * np.sqrt(model.scaled_total(a)))

    def distance(x):
        return (x / np.hypot(1, x * np.exp(-z))) @ weights

    def slope(x):
        return np.hypot(1, x * np.exp(-z))**(-3) @ weights

    def upper_node(x):
        return 1 + model.CV2 / (1 - x)

    def tangency(x):
        y = upper_node(x)
        return slope(x) + slope(y) - 2 * (distance(y) - distance(x)) / (y - x)

    x = 0.0 if tangency(0) >= 0 else brentq(tangency, 0, 1 - 1.e-8, xtol=1.e-13)
    y = upper_node(x)
    hot = (1 - x) / (y - x)
    lower = (1 - hot) * distance(x) + hot * distance(y)
    upper = distance(1.0)
    # Adaptive trajectory integration uses a=r*sinh(t) and the reference-expansion spline.
    independent = [(model.kernel(q * model.MU, end=end, start=model.MU)) for q in (x, y, 1)]
    error = max(abs((1-hot)*independent[0]+hot*independent[1]-lower),
                abs(independent[2]-upper))
    if error > 2.e-11 or abs((1 - hot)*x**2 + hot*y**2 - (1 + model.CV2)) > 1.e-12:
        raise ArithmeticError("Independent trajectory or moment check failed")
    return dict(minimum_Mpc=lower, supremum_Mpc=upper, lower_node_over_mu=x,
                upper_node_over_mu=y, upper_number_fraction=hot,
                adaptive_cross_check_abs_Mpc=error)


def results(model, end):
    mu = model.MU
    B = 1 + model.CV2
    upper = model.kernel(mu, end=end)
    lower = model.kernel(B * mu, end=end) / B
    effective = scale_in_cold_log(model, end)
    delayed = delayed_bounds(model, end, 128)
    fine = delayed_bounds(model, end, 256)
    for key in ("minimum_Mpc", "supremum_Mpc", "lower_node_over_mu", "upper_node_over_mu"):
        if abs(delayed[key] - fine[key]) > 2.e-11:
            raise ArithmeticError(f"Legendre order check failed for {key}")
    return dict(end_a=end, early_start=dict(minimum_Mpc=lower, supremum_Mpc=upper,
                fraction_of_upper=(upper-lower)/upper, effective_scale=effective,
                cold_width_estimate=np.log(B)/np.log(2*effective/mu)),
                start_at_mean_momentum=delayed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="Write the result to this JSON file")
    args = parser.parse_args()
    import model
    record = json.dumps(dict(mean_momentum_over_mass=model.MU, B=1+model.CV2,
                          equality=results(model, model.AEQ), today=results(model, 1.0)),
                     indent=2, allow_nan=False)
    if args.output is None:
        print(record)
    else:
        args.output.write_text(record + "\n")


if __name__ == "__main__":
    main()
