"""Finite common-start example in the prescribed Planck background."""
import json
import numpy as np
from scipy.optimize import brentq, linprog
from scipy.special import roots_legendre
import model


def solve(order):
    # x=r/mu, z=log(a/mu). This example starts at a_i=mu and ends at a=1.
    nodes, weights = roots_legendre(order)
    width = np.log(1 / model.MU)
    z = (nodes + 1) * width / 2
    inverse_scale = np.exp(-z)
    prefactor = model.MU * model.C / (100 * model.H) * width / 2
    weights = prefactor * weights * model.inverse_root_total(model.MU * np.exp(z))

    def distance(x):
        x = np.asarray(x)[..., None]
        return (x / np.hypot(1, x * inverse_scale)) @ weights

    def slope(x):
        return (1 + (x * inverse_scale)**2)**(-1.5) @ weights

    def upper_node(x):
        return 1 + model.CV2 / (1 - x)

    def tangent_condition(x):
        y = upper_node(x)
        return (slope(x) + slope(y)) / 2 - (distance(y) - distance(x)) / (y - x)

    x = brentq(tangent_condition, 0., 0.8, xtol=1e-13)
    y = upper_node(x)
    p = (1 - x) / (y - x)
    minimum = (1 - p) * distance(x) + p * distance(y)
    # The quadratic tangent at x and y has the same moment expectation.
    c2 = (slope(y) - slope(x)) / (2 * (y - x))
    c1 = slope(x) - 2 * c2 * x
    c0 = distance(x) - c1 * x - c2 * x**2
    assert c2 < 0 and abs(c0+c1+c2*(1+model.CV2)-minimum) < 1e-13
    independent = [(model.kernel(t * model.MU, start=model.MU)) for t in (x, y)]
    assert abs((1-p)*independent[0] + p*independent[1] - minimum) < 1e-13
    values = dict(x_over_mu=float(x), y_over_mu=float(y), hot_number_fraction=float(p),
                  minimum_Mpc=float(minimum), supremum_Mpc=float(distance(1.)),
                  early_nodes_Mpc=float(distance(1+model.CV2)/(1+model.CV2)))
    return distance, values


def main():
    _, coarse = solve(64)
    distance, result = solve(128)
    _, fine = solve(256)
    assert max(abs(profile[k] - result[k]) for profile in (coarse,fine)
               for k in ('minimum_Mpc','supremum_Mpc')) < 2e-13
    controls = {}
    for n in (129, 257, 513, 1025):
        x = np.linspace(0, 8, n)
        lp = linprog(distance(x), A_eq=[np.ones(n), x, x*x],
                     b_eq=[1, 1, 1+model.CV2], bounds=(0, None), method='highs',
                     options=dict(dual_feasibility_tolerance=1e-10,
                                  primal_feasibility_tolerance=1e-10))
        assert lp.success and lp.fun >= result['minimum_Mpc']-1.e-10
        controls[str(n)] = float(lp.fun - result['minimum_Mpc'])
    out = dict(start_a=model.MU, end_a=1., lower_support=0., B=1+model.CV2,
               half_line=result, restricted_grid_upper_endpoint_over_mu=8.,
               grid_minimum_minus_halfline_Mpc=controls)
    (model.ROOT/'results'/'finite_planck.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out,indent=2))


if __name__ == '__main__':
    main()
