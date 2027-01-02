"""Regenerate the check data with the full unified package, or validate the stored data in place."""
import argparse
import json
from pathlib import Path

import numpy as np
import pyblp
from repurchase import invert, panel


def compute():
    pyblp.options.verbose = False
    data = panel()
    products, agents, truth, beta = data
    beliefs = pyblp.BayesianBeliefs(((-.8, .15, .55), (.25, .48, .7)), prior=.4, belief_points=5,
                                    value_bounds=(-6., 4.))
    record = dict(quality=products['x'], price=products['prices'], nodes=agents['nodes0'][:4],
                  weights=agents['weights'][:4], delta=truth, price_coefficient=beta[-1], sigma=.3,
                  discount=.4, prior=beliefs.prior, regimes=beliefs.regimes)
    for name, law, method in [('fitted', None, 'joint'), ('learning', beliefs, 'nested')]:
        problem, fit = invert(*data, law, method)
        paths = problem.compute_dynamics(truth, [[.3]], beta=beta)[0]
        record[name] = {k: paths[k] for k in ('shares', 'inclusive_values', 'purchase_probabilities', 'holdings')}
        if law is not None:
            record[name]['posterior'] = paths['belief_probabilities']
            at = fit.theta.ravel()
            record[name]['objective'] = pyblp.QuasiBayes(fit, W=fit.W).evaluate(at)['objective'].item()
            record[name]['log_likelihood'] = pyblp.BayesianBLP(fit).evaluate(at)['log_likelihood'].item()
    return json.loads(json.dumps(record, default=lambda a: a.tolist(), allow_nan=False))


def compare(expected, actual):
    if isinstance(expected, dict):
        if expected.keys() != actual.keys():
            raise ValueError('Different fields in reference and new outputs.')
        for key in expected:
            compare(expected[key], actual[key])
    else:
        np.testing.assert_allclose(actual, expected, rtol=1e-8, atol=1e-9)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', type=Path, help='Write a new fixture to a fresh path')
    args = parser.parse_args()
    result = compute()
    if args.write:
        with args.write.open('x') as out:
            json.dump(result, out, indent=2)
            out.write('\n')
    else:
        compare(json.loads(Path(__file__).with_name('reference.json').read_text()), result)
        print('The unified solver reproduced the reference including both estimation targets.')
