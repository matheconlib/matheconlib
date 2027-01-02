"""Small common-point benchmark for the fitted AR(1) panel from MathEconLib #957."""
import argparse
import csv
import json
from pathlib import Path
import sys
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import check

DATA = json.loads((HERE.parent / 'reference.json').read_text())
POINTS = np.array([[.30, -1.35], [.20, -1.35], [.40, -1.35], [.30, -1.20],
                   [.30, -1.50], [.20, -1.50], [.40, -1.20]])
FD_STEP = 1e-5
Z = np.column_stack((np.random.default_rng(815).normal(size=(12, 3)), np.ones(12), DATA['quality']))
X = Z[:, -2:]
W = np.linalg.inv(Z.T @ Z / 12)
B = np.linalg.solve(X.T @ Z @ W @ Z.T @ X, X.T @ Z @ W @ Z.T)
KEYS = ['delta', 'shares', 'inclusive_values', 'purchase_probabilities', 'holdings']


def objective(delta, point):
    y = delta - point[1] * np.array(DATA['price'])
    xi = y - X @ (B @ y)
    moments = Z.T @ xi / 12
    return 12 * (moments @ W @ moments)


def solve(point):
    result, count, residual = check.solve(dict(DATA, sigma=point[0], price_coefficient=point[1]), 'fitted')
    assert residual < 1e-12
    np.testing.assert_allclose(result['holdings'].sum(2), np.broadcast_to(DATA['weights'], (4, 4)),
                               rtol=0, atol=1e-12)
    return result, count, residual, objective(result['delta'], point)


def finite(point, step):
    return np.array([(solve(point + dx)[3] - solve(point - dx)[3]) / (2 * step)
                     for dx in np.eye(2) * step])


def unified():
    import pyblp
    from repurchase import panel
    pyblp.options.verbose = False
    data, agents, truth, beta = panel()
    data['shares'] = np.array(DATA['fitted']['shares']).ravel()
    np.testing.assert_array_equal(data['demand_instruments'], Z[:, :3])
    forms = pyblp.Formulation('1 + x + prices'), pyblp.Formulation('0 + x')
    problem = pyblp.DynamicProblem(forms, data, agent_data=agents, model='repurchase', discount_factor=.4,
                                   grid_points=10, quadrature_nodes=5, share_inversion='joint')
    np.testing.assert_array_equal(problem.products.ZD, Z)
    def evaluate(point):
        sigma = [[point[0]]]
        fit = problem.solve(sigma=sigma, beta=[np.nan, np.nan, point[1]], optimization=pyblp.Optimization('return'),
                            method='1s', check_optimality='gradient')
        assert fit.fp_converged.all()
        np.testing.assert_allclose(fit.W, W, rtol=0, atol=1e-12)
        np.testing.assert_array_equal(fit.theta.ravel(), point)
        d = problem.compute_dynamics(fit.delta, sigma, beta=fit.beta)[0]
        return dict(delta=fit.delta.ravel(), **{k: d[k] for k in KEYS[1:]}), fit.objective.item(), fit.gradient.ravel()
    return evaluate


def write_input(path):
    records = [DATA[k] for k in ('price', 'quality', 'nodes', 'weights')]
    records.extend([np.ravel(DATA['fitted']['shares']), check.NODES, check.WEIGHTS, Z.ravel(), POINTS.ravel()])
    with path.open('x') as out:
        for record in records:
            out.write(' '.join(format(v, '.17g') for v in record) + '\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--unified', action='store_true')
    args = parser.parse_args()
    args.directory.mkdir()
    write_input(args.directory / 'input.txt')
    evaluate = unified() if args.unified else None
    with (args.directory / 'reference.csv').open('x', newline='') as fp:
        out = csv.writer(fp, lineterminator='\n')
        out.writerow(['point', 'sigma', 'price_coefficient', 'iterations', 'residual', 'objective',
                      'dQ_dsigma', 'dQ_dprice', 'fd_half_step_gap', *(['objective_gap', 'gradient_gap',
                      *[k + '_gap' for k in KEYS]] if evaluate else [])])
        for i, point in enumerate(POINTS):
            data, it, error, q = solve(point)
            grad = finite(point, FD_STEP)
            half = finite(point, FD_STEP / 2)
            np.testing.assert_allclose(grad, half, atol=1e-7, rtol=0)
            row = [i, *point, it, error, q, *grad, np.max(abs(grad - half))]
            if evaluate:
                d, value, g = evaluate(point)
                np.testing.assert_allclose(value, q, atol=1e-9, rtol=0)
                np.testing.assert_allclose(g, grad, atol=1e-6, rtol=0)
                for k in KEYS:
                    np.testing.assert_allclose(d[k], data[k], atol=1e-9, rtol=0, err_msg=k)
                row.extend([abs(value-q), np.max(abs(g-grad)), *[np.max(abs(d[k]-data[k])) for k in KEYS]])
            out.writerow(row)
            flat = np.concatenate([data[k].ravel() for k in KEYS])
            np.savetxt(args.directory / f'point-{i}.txt', flat, fmt='%.17e')
            print(i, 'iterations', it, 'objective', q, 'gradient', grad, flush=True)


if __name__ == '__main__':
    main()
