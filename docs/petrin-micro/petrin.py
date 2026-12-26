"""Differentiate ten Petrin survey moments through BLP share inversion with a single adjoint per year."""
import argparse
import csv
from dataclasses import dataclass
import json
from pathlib import Path
from time import perf_counter

import numpy as np


@dataclass
class Market:
    w: np.ndarray                 # integration weights
    s: np.ndarray                 # observed product shares
    a: np.ndarray                 # agent factors of the 13 taste derivatives
    b: np.ndarray                 # product factors of the 13 taste derivatives
    groups: np.ndarray            # four vehicle types plus all inside goods
    demographics: np.ndarray      # age and family size
    buyers: np.ndarray            # middle and high income indicators


def load(directory, ref):
    """Use only the sample CSV files. No calls to the PyBLP estimator."""
    def read(which):
        return np.genfromtxt(directory / f'petrin_{which}.csv', names=True, delimiter=',', dtype=float)

    with (directory/'petrin_values.csv').open(newline='', encoding='utf-8-sig') as stream:
        values = dict(list(csv.reader(stream))[1:])
    np.testing.assert_array_equal([float(values[key]) for key in ref['names']], ref['targets'])
    products, agents = read('products'), read('agents')
    years = np.unique(products['market_ids'])
    np.testing.assert_array_equal(years, np.unique(agents['market_ids']))
    if (products.size, agents.size, years.size) != (2407, 13000, 13):
        raise ValueError('Expected the 13-market Petrin example from PyBLP.')

    markets = []
    for year in years:
        p = products[products['market_ids'] == year]
        h = agents[agents['market_ids'] == year]
        w, s = h['weights'].copy(), p['shares'].copy()
        if np.any(w < 0) or not np.isclose(w.sum(), 1.) or np.any(s <= 0) or not s.sum() < 1:
            raise ValueError(f'Invalid weights or shares in {year:g}.')
        vehicles = np.column_stack([p[k] for k in ('mi', 'sw', 'su', 'pv')])
        income = np.column_stack([h[k] for k in ('low', 'mid', 'high')])
        nodes = np.column_stack([h[f'nodes{k}'] for k in range(6)])
        family = (np.log(h['fs'])*h['fv'])[:, None]
        a = np.column_stack((nodes, income/h['income'][:, None], np.repeat(family, 4, axis=1)))
        b = np.column_stack((np.ones(p.size), p['hpwt'], p['space'], p['air'], p['mpd'], p['fwd'],
                             -np.repeat(p['prices'][:, None], 3, axis=1), vehicles))
        markets.append(Market(w, s, a, b, np.column_stack((vehicles, np.ones(p.size))),
                              np.column_stack((h['age'], h['fs'])), income[:, 1:]))
    return markets


def invert(m, theta):
    """Hold empirical shares fixed. Scale both outside and inside exponentials by each agent's maximum."""
    mu = (m.a * theta) @ m.b.T
    scale = np.maximum(0., mu.max(axis=1))
    outside = np.exp(-scale)
    factors = np.exp(mu - scale[:, None])
    d = m.s / (1 - m.s.sum())
    for _ in range(5000):
        denominator = outside + factors @ d
        implied = d * (factors.T @ (m.w / denominator))
        if not (np.all(implied > 0) and np.isfinite(implied).all()):
            raise ArithmeticError('Invalid share inversion.')
        if np.max(np.abs(np.log(implied / m.s))) < 5e-14:
            return factors * d / denominator[:, None]
        d *= m.s / implied
    raise RuntimeError('Share inversion exceeded its iteration limit.')


def moments(markets, probabilities):
    """Aggregate across years before division. Outside choices enter the two income denominators."""
    numer = np.zeros(10)
    denom = np.zeros(10)
    for m, p in zip(markets, probabilities):
        counts = m.w[:, None] * (p @ m.groups)
        numer[:8] += (m.demographics.T @ counts[:, :4]).ravel()
        denom[:8] += np.tile(counts[:, :4].sum(axis=0), 2)
        numer[8:] += m.buyers.T @ counts[:, 4]
        denom[8:] += m.buyers.T @ m.w
    if not np.all(denom > 0):
        raise ValueError('A survey conditioning event has zero mass.')
    return numer / denom, denom


def adjoint(markets, probabilities, means, denom, v):
    """Gradient of v' times model moments, holding the observed shares fixed."""
    result = np.zeros(13)
    for m, p in zip(markets, probabilities):
        # Contracts all ten ratios before differentiating conditional logit probabilities.
        weight = (v[:8] / denom[:8]).reshape(2, 4)
        scores = m.demographics @ weight - (means[:8].reshape(2, 4) * weight).sum(axis=0)
        buy = m.buyers @ (v[8:] / denom[8:])
        reward = np.column_stack((scores, buy)) @ m.groups.T
        wp = m.w[:, None] * p
        jac = np.diag(wp.sum(axis=0)) - p.T @ wp
        direct = wp * (reward - (p * reward).sum(axis=1, keepdims=True))
        shadow = np.linalg.solve(jac.T, direct.sum(axis=0))
        net = direct - wp * (shadow - (p @ shadow)[:, None])
        result += (m.a * (net @ m.b)).sum(axis=0)
    return result


def forward(markets, probabilities, means, denom):
    """Independent forward differentiation. Stream the 13 probability tangents, one at a time."""
    jacobian = np.zeros((10, 13))
    for m, p in zip(markets, probabilities):
        wp = m.w[:, None] * p
        jac = np.diag(wp.sum(axis=0)) - p.T @ wp
        partial = (wp.T @ m.a) * m.b - wp.T @ (m.a * (p @ m.b))
        delta = np.linalg.solve(jac, -partial)
        for k in range(13):
            du = np.outer(m.a[:, k], m.b[:, k]) + delta[:, k]
            tangent = wp * (du - (p*du).sum(axis=1, keepdims=True))
            counts = tangent @ m.groups
            top = (m.demographics.T @ counts[:, :4]).ravel()
            bottom = np.tile(counts[:, :4].sum(axis=0), 2)
            jacobian[:8, k] += (top - means[:8]*bottom) / denom[:8]
            jacobian[8:, k] += (m.buyers.T @ counts[:, 4]) / denom[8:]
    return jacobian


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--data', type=Path, help='Directory with the three Petrin CSV files')
    parser.add_argument('--runs', type=int, default=0, help='Paired timings for one scalar gradient')
    args = parser.parse_args()
    if args.runs < 0:
        parser.error('Choose a nonnegative run count.')
    if args.data is None:
        from importlib.util import find_spec
        spec = find_spec('pyblp')
        if not spec or not spec.origin:
            parser.error('Install pyblp for its data or pass --data.')
        args.data = Path(spec.origin).parent/'data'
    ref = json.loads(Path(__file__).with_name('reference.json').read_text())
    markets = load(args.data, ref)
    theta = np.array(ref['theta'])
    probabilities = [invert(m, theta) for m in markets]
    share_error = max(np.max(np.abs(m.w @ p - m.s)) for m, p in zip(markets, probabilities))
    np.testing.assert_allclose(share_error, 0, atol=1e-12)
    means, denom = moments(markets, probabilities)
    np.testing.assert_allclose(means, ref['model'], atol=1e-10, rtol=0)
    # PyBLP stores data minus model. The two routines above differentiate model means.
    expected = -np.asarray(ref['residual_jacobian'])
    common = markets, probabilities, means, denom
    jac = forward(*common)
    rev = np.array([adjoint(*common, e) for e in np.eye(10)])
    np.testing.assert_allclose(jac, expected, atol=1e-9, rtol=0)
    np.testing.assert_allclose(rev, expected, atol=1e-9, rtol=0)
    np.testing.assert_allclose(rev, jac, atol=1e-10, rtol=0)
    print(f'Maximum absolute share error {share_error:.3g}')
    print(f'Maximum moment error {np.max(np.abs(means-ref["model"])):.3g}')
    print(f'Maximum Jacobian error versus PyBLP {np.max(np.abs(rev-expected)):.3g}')
    print(f'Maximum forward versus adjoint error {np.max(np.abs(jac-rev)):.3g}')

    # A derivative test independent of the stored Jacobian. Re-invert at both perturbed parameters.
    v = means - np.array(ref['targets'])
    direction = np.linspace(-1., 1., theta.size)
    direction /= np.linalg.norm(direction)
    def loss(at):
        current = [invert(m, at) for m in markets]
        residual = moments(markets, current)[0] - ref['targets']
        return .5 * (residual @ residual)
    h = 2e-5
    finite = (loss(theta + h*direction) - loss(theta - h*direction)) / (2*h)
    gradient = adjoint(*common, v)
    np.testing.assert_allclose(gradient @ direction, finite, atol=1e-8, rtol=1e-6)
    print(f'Directional derivative error {abs(gradient @ direction - finite):.3g}')

    if args.runs:
        times = {'forward': [], 'adjoint': []}
        methods = [('forward', lambda: v @ forward(*common)), ('adjoint', lambda: adjoint(*common, v))]
        for trial in range(args.runs):
            for name, evaluate in methods[::(-1 if trial % 2 else 1)]:
                start = perf_counter()
                result = evaluate()
                times[name].append(perf_counter()-start)
                np.testing.assert_allclose(result, gradient, atol=1e-10, rtol=0)
        for name, values in times.items():
            print(name, 'seconds', ' '.join(f'{x:.6f}' for x in values))
        print(f'Scalar micro-gradient speedup {np.median(times["forward"])/np.median(times["adjoint"]):.2f}x')


if __name__ == '__main__':
    main()
