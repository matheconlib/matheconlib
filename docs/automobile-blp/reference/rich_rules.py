"""Reproducible finite integration experiments for the automobile model."""

import json
from pathlib import Path

import numpy as np
from scipy.special import ndtri
from scipy.stats import qmc

LOG_MEANS = np.array(
    [
        2.01156,
        2.06526,
        2.07843,
        2.05775,
        2.02915,
        2.05346,
        2.06745,
        2.09805,
        2.10404,
        2.07208,
        2.06019,
        2.06561,
        2.07672,
        2.10437,
        2.12608,
        2.16426,
        2.18071,
        2.18856,
        2.21250,
        2.18377,
    ]
)
SD = 1.72
II, JJ = np.tril_indices(5)
ROOT = Path(__file__).resolve().parents[1]
INITIAL = np.r_[
    np.where(II == JJ, np.array([3.612, 4.628, 1.818, 1.050, 2.056])[II], 0.01), 43.501
]
PILOT = INITIAL.copy()
PILOT[np.r_[(II == JJ) | (JJ > 0), True]] = json.loads(
    (ROOT / "examples/pilot.json").read_text()
)
PILOT[PILOT == 0] = 0.01
START = {
    "pilot": PILOT,
    "initial": INITIAL,
    "small": np.r_[np.where(II == JJ, 1.0, 0.01), 25.0],
}


def normal(n, seed):
    points = qmc.Sobol(6, scramble=True, seed=seed, bits=40).random_base2(
        int(np.ceil(np.log2(n)))
    )[:n]
    return ndtri(np.clip(points, 2**-42, 1 - 2**-42))


def make(csv, folder, family, n, seed):
    csv = Path(csv)
    if family == "supplied":
        return csv / "blp_agents.csv"
    name = Path(folder) / f"{family}-{n}-{seed}.csv"
    if name.exists():
        return name
    if family == "sobol":
        z = normal(n, seed)
        w = np.full(n, 1.0 / n)
    elif family == "halton":
        z = ndtri(qmc.Halton(6, scramble=True, seed=seed).random(n))
        w = np.full(n, 1.0 / n)
    elif family == "tilt":
        z, w = importance(n, seed)
    else:
        raise ValueError(family)
    data = np.column_stack(
        [
            np.repeat(np.arange(1971, 1991), n),
            np.tile(w, 20),
            np.tile(z[:, 1:], (20, 1)),
            np.exp(LOG_MEANS[:, None] + SD * z[:, 0]).ravel(),
        ]
    )
    import os

    tmp = name.with_suffix("." + str(os.getpid()) + ".tmp")
    np.savetxt(
        tmp,
        data,
        delimiter=",",
        header="market_ids,weights,nodes0,nodes1,nodes2,nodes3,nodes4,income",
        comments="",
        fmt=["%d"] + ["%.17g"] * 7,
    )
    tmp.replace(name)
    return name


def importance(n, seed):
    """Stratified defensive normal mixture. Emphasize higher income and inside tastes."""
    if n % 4:
        raise ValueError("tilt uses blocks divisible by four")
    mu = np.array([1.45, 0.95, 0.0, 0.0, 0.0, 0.0])
    i, j = np.random.SeedSequence(seed).generate_state(2)
    z = np.vstack([normal(n // 4, int(i)), normal(n - n // 4, int(j)) + mu])
    w = 1.0 / (n * (0.25 + 0.75 * np.exp(z @ mu - 0.5 * (mu @ mu))))
    return z, w
