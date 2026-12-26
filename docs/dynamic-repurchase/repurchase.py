"""Invert a synthetic durable-goods panel under fitted AR(1) expectations and consumer learning."""
import numpy as np
import pyblp


def panel():
    """Four years, three products per year, and four persistent consumer types."""
    rng = np.random.default_rng(815)
    t, j, i = 4, 3, 4
    z = rng.normal(size=(t*j, 3))
    prices = np.exp(.1*z[:, 0] + .15*rng.normal(size=t*j))
    quality = rng.normal(size=t*j)
    years = np.arange(t)
    products = dict(
        market_ids=np.repeat(years, j), periods=np.repeat(years, j), panel_ids=np.zeros(t*j, int),
        product_ids=np.tile(np.arange(j), t), firm_ids=np.tile(np.arange(j), t), x=quality, prices=prices,
        shares=np.full(t*j, .1/j), demand_instruments=z,
    )
    agents = dict(market_ids=np.repeat(years, i), nodes0=np.tile(np.linspace(-1, 1, i), t),
                  weights=np.full(t*i, 1/i))
    beta = [-1.4, .25, -1.35]
    truth = beta[0] + beta[1]*quality + beta[2]*prices + rng.normal(0, .08, t*j)
    return products, agents, truth, beta


def invert(products, agents, truth, beta, beliefs, method):
    forms = (pyblp.Formulation('1 + x + prices'), pyblp.Formulation('0 + x'))
    settings = dict(agent_data=agents, model='repurchase', discount_factor=.4, grid_points=10,
                    quadrature_nodes=5, beliefs=beliefs, share_inversion=method)
    generator = pyblp.DynamicProblem(forms, products, **settings)
    observed = generator.compute_shares(truth, sigma=[[.3]], beta=beta).ravel()
    problem = pyblp.DynamicProblem(forms, dict(products, shares=observed), **settings)
    # Fix price sensitivity and heterogeneity at their generating values for this inversion.
    fit = problem.solve(sigma=[[.3]], beta=[np.nan, np.nan, beta[-1]], optimization=pyblp.Optimization('return'),
                        method='1s', check_optimality='gradient')
    recovered = fit.delta.ravel()
    predicted = problem.compute_shares(recovered, sigma=[[.3]], beta=beta).ravel()
    np.testing.assert_allclose(recovered, truth, atol=2e-8, rtol=0)
    np.testing.assert_allclose(predicted, observed, atol=1e-9, rtol=0)
    label = 'Bayesian learning' if beliefs else 'AR(1)'
    print(f'{label}, {method} inversion, maximum share error {np.max(np.abs(predicted-observed)):.3g}')
    return problem, fit


def main():
    pyblp.options.verbose = False
    data = panel()
    _, joint = invert(*data, None, 'joint')
    _, nested = invert(*data, None, 'nested')
    np.testing.assert_allclose(joint.delta, nested.delta, atol=2e-8, rtol=0)
    beliefs = pyblp.BayesianBeliefs(((-.8, .15, .55), (.25, .48, .7)), prior=.4, belief_points=5,
                                    value_bounds=(-6., 4.))
    problem, fit = invert(*data, beliefs, 'nested')
    paths = problem.compute_dynamics(fit.delta, fit.sigma, pi=fit.pi, beta=fit.beta)[0]
    posterior = paths['belief_probabilities']
    np.testing.assert_allclose(posterior, beliefs.filter(paths['inclusive_values']), atol=1e-12, rtol=0)
    print('First type, posterior probability of regime 1 by year', posterior[:, 0].round(6))

    # Consumer learning above and posterior evaluation of the structural parameters are separate.
    at = fit.theta.ravel()
    gmm = pyblp.QuasiBayes(fit, W=fit.W).evaluate(at)
    full = pyblp.BayesianBLP(fit).evaluate(at)
    np.testing.assert_allclose(gmm['objective'], fit.objective.ravel(), atol=1e-8, rtol=0)
    if not np.isfinite(full['log_likelihood']).all():
        raise ValueError('The likelihood is not finite.')
    print('GMM objective', gmm['objective'].item())
    print('Full demand log likelihood', full['log_likelihood'].item())


if __name__ == '__main__':
    main()
