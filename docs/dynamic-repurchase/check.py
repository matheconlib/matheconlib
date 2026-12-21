"""NumPy-only repurchase inversion. Only the inputs and observed shares enter the iteration."""
import json
from pathlib import Path

import numpy as np


NODES, WEIGHTS = np.polynomial.hermite_e.hermegauss(5)
WEIGHTS = WEIGHTS / WEIGHTS.sum()


def interpolation(grid, point, extrapolate=False):
    """Weights for linear interpolation on one uniform axis."""
    position = np.maximum(0., (point-grid[0])/(grid[1]-grid[0]))
    if not extrapolate:
        position = np.minimum(position, len(grid)-1)
    left = np.minimum(position.astype(int), len(grid)-2)
    fraction = (position-left)[..., None]
    identity = np.eye(len(grid))
    return identity[left]*(1-fraction) + identity[left+1]*fraction


def fitted(path):
    """Refit a clipped AR(1) to this type's current inclusive values."""
    previous, current = path[:-1], path[1:]
    dx = previous-previous.mean()
    slope = np.clip(dx @ (current-current.mean()) / (dx @ dx), -.95, .95) if dx @ dx > 1e-14 else 0.
    intercept = current.mean() - slope*previous.mean()
    sd = max(np.linalg.norm(current-intercept-slope*previous) / np.sqrt(len(path)-3), 1e-8)
    mean, radius = intercept/(1-slope), 4*sd/np.sqrt(1-slope**2)
    image = intercept+slope*path
    span = max(np.ptp(path), sd)
    low = min(min(path.min(), image.min())-4*sd, max(mean-radius, path.min()-span))
    high = max(max(path.max(), image.max())+4*sd, min(mean+radius, path.max()+span))
    grid = np.linspace(low, high, 10)

    def transition(x):
        future = intercept+slope*x[:, None]+sd*NODES
        return np.einsum('n,rnk->rk', WEIGHTS, interpolation(grid, future, extrapolate=True))

    return grid, transition(grid), transition(path), None


def learning(path, laws, prior):
    """Integrate over the latent regime and its updated posterior after every simulated transition."""
    x_axis = np.linspace(-6., 4., 10)
    q_axis = np.linspace(0., 1., 5)
    x_grid, q_grid = np.repeat(x_axis, 5), np.tile(q_axis, 10)

    def update(x, q, y):
        likelihood = [np.exp(-.5*((y-a-b*x)/sd)**2)/sd for a, b, sd in laws]
        return q*likelihood[1] / ((1-q)*likelihood[0]+q*likelihood[1])

    q_path = [prior]
    for previous, current in zip(path[:-1], path[1:]):
        q_path.append(update(previous, q_path[-1], current))

    def transition(x, q):
        x, q = x[:, None], q[:, None]
        matrix = np.zeros((len(x), len(x_axis), len(q_axis)))
        for (a, b, sd), prob in zip(laws, (1-q, q)):
            y = a + b*x + sd*NODES
            updated = update(x, q, y)
            matrix += np.einsum('rn,rnj,rnk->rjk', prob*WEIGHTS, interpolation(x_axis, y),
                                interpolation(q_axis, updated))
        return matrix.reshape(len(x), -1)

    posterior = np.asarray(q_path)
    return x_grid, transition(x_grid, q_grid), transition(path, posterior), posterior


def solve(data, model):
    """A small simultaneous fixed point for the four-year fixture. No warm starts from fitted values."""
    shares = np.asarray(data[model]['shares']).reshape(4, 3)
    weights = np.asarray(data['weights'])
    beta = data['discount']
    payment = data['price_coefficient'] * np.asarray(data['price'])
    mu = data['sigma'] * np.outer(data['nodes'], data['quality'])
    periods, products = shares.shape
    types, holdings = len(weights), shares.size + 1
    total = shares.sum(axis=1)
    x = np.tile(np.log(total/(1-total))[:, None], (1, types))
    value = np.zeros((types, holdings, 10 if model == 'fitted' else 50))

    for iteration in range(1, 1001):
        grid, future, observed, posterior = [], [], [], []
        for i in range(types):
            if model == 'fitted':
                state, p, a, q = fitted(x[:, i])
            else:
                state, p, a, q = learning(x[:, i], data['regimes'], data['prior'])
            grid.append(state)
            future.append(p @ value[i].T)
            observed.append(a @ value[i].T)
            posterior.append(q)

        expected = np.stack(observed, axis=1)
        flow = np.zeros((types, holdings))
        mass = np.zeros_like(flow)
        mass[:, 0] = weights
        delta = np.empty(shares.size)
        new_x = np.empty_like(x)
        implied = np.empty_like(shares)
        purchase = np.empty_like(x)
        history = []
        for t in range(periods):
            first = t*products
            rows = slice(first, first+products)
            new = slice(1+first, 1+first+products)
            old = slice(0, 1+first)
            history.append(mass.copy())
            keep = flow[:, old] + beta*expected[t, :, old]
            # With x and V given, each sales equation is linear in exp(delta_j).
            scale = np.sum(mass[:, old] * np.exp(-np.logaddexp(x[t, :, None], keep)), axis=1)
            offset = mu[:, rows] + beta*expected[t, :, new]
            delta[rows] = np.log(shares[t]) - np.log(scale @ np.exp(offset))
            flow[:, new] = delta[rows] + mu[:, rows] - payment[rows]
            buy = delta[rows] + offset
            new_x[t] = np.logaddexp.reduce(buy, axis=1)
            # Update holdings using normalized probabilities at the new inclusive value.
            fraction = 1/(1 + np.exp(keep-new_x[t, :, None]))
            total_buying = np.sum(mass[:, old]*fraction, axis=1)
            purchase[t] = total_buying / weights
            mass[:, old] *= 1-fraction
            mass[:, new] = total_buying[:, None] * np.exp(buy-new_x[t, :, None])
            implied[t] = mass[:, new].sum(axis=0)

        new_value = np.logaddexp(np.asarray(grid)[:, None, :], flow[:, :, None] +
                                 beta*np.asarray(future).transpose(0, 2, 1))
        error = max(np.max(np.abs(new_x-x)), np.max(np.abs(new_value-value)))
        if not np.isfinite(error):
            raise ArithmeticError('Nonfinite fixed point.')
        if error < 1e-12:
            result = dict(delta=delta, shares=implied.ravel(), inclusive_values=new_x,
                          holdings=np.asarray(history), purchase_probabilities=purchase)
            if model == 'learning':
                result['posterior'] = np.asarray(posterior).T
            return result, iteration, error
        x += .65*(new_x-x)
        value += .65*(new_value-value)
    raise RuntimeError(f'{model} failed to converge in {iteration} iterations.')


def main():
    data = json.loads(Path(__file__).with_name('reference.json').read_text())
    for name in ('fitted', 'learning'):
        result, steps, error = solve(data, name)
        expected = dict(data[name], delta=data['delta'])
        print(f'{name} converged in {steps} iterations with residual {error:.3g}')
        for field, value in result.items():
            gap = np.max(np.abs(value-expected[field]))
            print(f'  {field} maximum error {gap:.3g}')
            np.testing.assert_allclose(value, expected[field], atol=1e-9, rtol=0)
        np.testing.assert_allclose(result['holdings'].sum(axis=2), np.tile(data['weights'], (4, 1)),
                                   atol=1e-12, rtol=0)


if __name__ == '__main__':
    main()
