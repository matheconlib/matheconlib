"""Problem and design helpers from the original PyBLP reference run."""

import os
from pathlib import Path

for var in (
    "OPENBLAS_NUM_THREADS",
    "OMP_NUM_THREADS",
    "MKL_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "NUMEXPR_NUM_THREADS",
    "BLIS_NUM_THREADS",
):
    os.environ[var] = "1"

import numpy as np  # noqa: E402
import pyblp as b  # noqa: E402
import scipy.linalg as la  # noqa: E402

root = Path(__file__).resolve().parents[1]

b.options.verbose = False
b.options.weights_tol = (
    np.inf
)  # documented importance sampling weights, retained as supplied
ii, jj = np.tril_indices(5)
diag = ii == jj
cols = np.array([0, 2, 3, 4, 5])
X0 = np.r_[
    np.where(diag, np.array([3.612, 4.628, 1.818, 1.050, 2.056])[ii], 0.01), 43.501
]


def make_problem(agents_csv=None):
    def read(path):
        data = np.genfromtxt(
            path, delimiter=",", names=True, encoding="utf8", dtype=None
        )
        return {k: data[k] for k in data.dtype.names}

    prod = read(b.data.BLP_PRODUCTS_LOCATION)
    agents = read(b.data.BLP_AGENTS_LOCATION if agents_csv is None else agents_csv)
    forms = tuple(
        map(
            b.Formulation,
            (
                "1+hpwt+air+mpd+space",
                "1+prices+hpwt+air+mpd+space",
                "1+log(hpwt)+air+log(mpg)+log(space)+trend",
            ),
        )
    )
    pr = b.Problem(
        forms, prod, b.Formulation("0 + I(1 / income)"), agents, costs_type="log"
    )
    return pr, prod, agents


class Sample:
    def __init__(self, inputs):
        pr, prod, _ = inputs
        self.pr, self.prod, self.agents = inputs
        self.n = n = len(prod["shares"])
        self.xd, self.xs, self.zd, self.zs = [
            np.asarray(getattr(pr.products, name), float)
            for name in ("X1", "X3", "ZD", "ZS")
        ]
        self.A = la.block_diag(self.zd.T @ self.xd, self.zs.T @ self.xs) / n
        self.W0 = la.inv(la.block_diag(self.zd.T @ self.zd, self.zs.T @ self.zs) / n)
        self.groups = np.unique(prod["clustering_ids"], return_inverse=True)[1]


def mask(model):
    """Allow a full loading matrix, or a correlated hpwt, mpd, space block."""
    if model == "full":
        return np.ones(16, dtype=bool)
    if model == "attributes":
        return np.r_[diag | ((ii > 0) & (jj > 0)), True]
    if model != "block":
        raise ValueError(model)
    return np.r_[diag | (np.isin(ii, [1, 3, 4]) & np.isin(jj, [1, 3, 4])), True]
