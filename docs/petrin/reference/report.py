"""Read saved output of all three estimation programs. Never used by the estimator."""

import csv
import re
from pathlib import Path
from statistics import median

import numpy as np

root = Path(__file__).resolve().parents[1]
out = root / "results"


def read(name):
    return {
        line.split(",", 1)[0]: np.fromstring(line.split(",", 1)[1], sep=",")
        for line in (out / f"{name}.csv").read_text().splitlines()
    }


def ref(name):
    with np.load(out / f"{name}.npz", allow_pickle=False) as d:
        names = [
            "theta",
            "beta",
            "gamma",
            "objective",
            "xi",
            "omega",
            "delta",
            "tilde_costs",
            "gradient",
            "moments",
            "W",
            "updated_W",
            "micro",
            "moments_jacobian",
            "moments_covariances",
            "xi_by_theta_jacobian",
            "omega_by_theta_jacobian",
            "micro_by_theta_jacobian",
            "parameter_covariances",
            "parameter_sensitivity",
            "hessian",
            "price",
            "costs",
        ]
        r = {k: d[k].ravel() for k in names if k in d.files}
        r["se"] = np.sqrt(np.diag(d["parameter_covariances"]) / 2407)
        if "converged" in d.files:
            assert d["converged"].item() and d["fp_converged"].all()
            assert not d["clipped_costs"].any() and not d["clipped_shares"].any()
            np.testing.assert_allclose(
                r["se"],
                np.concatenate(
                    [
                        d["sigma_se"].diagonal()[[0, 2, 3, 4, 5, 6]],
                        d["pi_se"][1, 1:4],
                        d["pi_se"][7:11, 4],
                        d["beta_se"].ravel(),
                        d["gamma_se"].ravel(),
                    ]
                ),
                rtol=1e-10,
            )
        return r


def complete(r):
    r["parameters"] = np.r_[r["theta"], r["beta"], r["gamma"]]
    r["costs"] = np.exp(r["tilde_costs"])
    return r


def diff(a, b):
    assert a.shape == b.shape and np.isfinite(a).all() and np.isfinite(b).all()
    return float(np.max(abs(a - b)))


def row(label, a, b):
    m = diff(a, b)
    rel = np.linalg.norm(a - b) / max(np.linalg.norm(b), 1e-14)
    return [*label, m, rel]


comparisons = []
for step in range(3):
    rust = complete(read("rust" + str(step)))
    for engine in ["stock", "unified"]:
        py = complete(ref(engine + str(step)))
        for k in sorted(rust.keys() & py.keys()):
            comparisons.append(row([str(step), engine, k], rust[k], py[k]))
        for k, tol in [
            ("parameters", 1e-4),
            ("objective", 1e-4),
            ("se", 1e-4),
            ("costs", 1e-4),
        ]:
            assert diff(rust[k], py[k]) < tol, (step, engine, k, diff(rust[k], py[k]))
    print(
        "step",
        step,
        "N evaluations",
        rust["stats"][2],
        "objective",
        rust["objective"][0],
        "max gradient",
        max(abs(rust["gradient"])),
        "diagnostics",
        rust["diagnostics"],
    )
common = complete(read("common_rust"))
common["price"] = np.fromfile(out / "common_rust_price.f64", dtype="<f8")
for engine in ["stock", "unified"]:
    py = complete(ref("common_" + engine))
    assert len(common["price"]) == len(py["price"]) == 451525
    assert np.array_equal(common["theta"], py["theta"]) and np.array_equal(
        common["W"], py["W"]
    )
    print("fixed theta and W vs", engine)
    for k in sorted(common.keys() & py.keys()):
        comparisons.append(row(["fixed", engine, k], common[k], py[k]))
        print(k, "max {:.6g} norm_rel {:.6g}".format(*tuple(comparisons[-1][-2:])))
    for k, tol in [
        ("price", 1e-10),
        ("xi_by_theta_jacobian", 1e-7),
        ("omega_by_theta_jacobian", 1e-7),
        ("micro_by_theta_jacobian", 1e-7),
        ("objective", 1e-7),
        ("se", 1e-5),
        ("hessian", 0.01),
    ]:
        assert diff(common[k], py[k]) < tol, (engine, k)
    print(
        "Common point minimum Hessian eigenvalues",
        engine,
        np.linalg.eigvalsh(py["hessian"].reshape(13, 13))[0],
        "Rust",
        np.linalg.eigvalsh(common["hessian"].reshape(13, 13))[0],
    )
with open(out / "discrepancies.csv", "w", newline="") as f:
    table = csv.writer(f, lineterminator="\n")
    table.writerow(
        [
            "step_or_evaluation",
            "compare_rust_with",
            "quantity",
            "max_absolute_difference",
            "relative_L2_difference",
        ]
    )
    table.writerows(comparisons)


labels = ["sigma:" + x for x in ["constant", "hpwt", "space", "air", "mpd", "fwd"]]
labels += ["pi:-prices*" + x + "/income" for x in ("low", "mid", "high")]
labels += ["pi:" + x + "*log(fs)*fv" for x in ("mi", "sw", "su", "pv")]
labels += [
    "beta:" + x
    for x in (
        "constant",
        "hpwt",
        "space",
        "air",
        "mpd",
        "fwd",
        "mi",
        "sw",
        "su",
        "pv",
        "pgnp",
        "trend",
        "trend2",
    )
]
labels += [
    "gamma:" + x
    for x in (
        "constant",
        "log(hpwt)",
        "log(wt)",
        "log(mpg)",
        "air",
        "fwd",
        "trend",
        "jp",
        "eu",
        "trend*jp",
        "trend*eu",
        "log(q)",
    )
]
engines = {
    "rust": rust,
    "stock": complete(ref("stock2")),
    "unified": complete(ref("unified2")),
}
assert len(labels) == 38
with open(out / "estimates.csv", "w", newline="") as f:
    writer = csv.writer(f, lineterminator="\n")
    writer.writerow(
        ["parameter"]
        + [n + "_" + x for n in engines for x in ["estimate", "clustered_se"]]
    )
    for j, l in enumerate(labels):
        writer.writerow(
            [l] + [e[x][j] for e in engines.values() for x in ["parameters", "se"]]
        )
with open(out / "survey.csv", "w", newline="") as f:
    table = csv.writer(f, lineterminator="\n")
    table.writerow(
        [
            "CEX_moment",
            "target",
            "rust_prediction",
            "stock_prediction",
            "unified_prediction",
            "rust_target_minus_prediction",
        ]
    )
    names = [
        "E[" + d + " | " + c + "]"
        for d in ("age", "fs")
        for c in ("mi", "sw", "su", "pv")
    ] + ["E[new | mid]", "E[new | high]"]
    targets = (
        np.load(out / "stock2.npz", allow_pickle=False)["micro_values"].ravel()
        + engines["stock"]["micro"]
    )
    np.testing.assert_allclose(
        targets,
        [0.783, 0.73, 0.74, 0.652, 3.86, 3.17, 2.97, 3.47, 0.0794, 0.1581],
        atol=1e-12,
        rtol=0,
    )
    for i, label in enumerate(names):
        table.writerow(
            [
                label,
                targets[i],
                *[targets[i] - r["micro"][i] for r in engines.values()],
                rust["micro"][i],
            ]
        )
with open(out / "covariance.csv", "w", newline="") as f:
    table = csv.writer(f, lineterminator="\n")
    table.writerow(["parameter"] + labels)
    for name, row0 in zip(labels, rust["parameter_covariances"].reshape(38, 38) / 2407):
        table.writerow([name, *row0])
print("Hessian at fitted points with default difference steps, min eigenvalue")
for label, e in engines.items():
    print(label, np.linalg.eigvalsh(e["hessian"].reshape(13, 13))[0])
print("Gradient gap decomposition holding theta,W fixed")
for engine in ["stock", "unified"]:
    refpt = ref("common_" + engine)

    def G(r):
        return r["moments_jacobian"].reshape(73, 38)[:, :13]

    W = common["W"].reshape(73, 73)
    moments_effect = 2 * 2407 * G(refpt).T @ W @ (common["moments"] - refpt["moments"])
    derivatives_effect = 2 * 2407 * (G(common) - G(refpt)).T @ W @ common["moments"]
    print(
        engine,
        "moments, Jacobian, numerical remainder",
        max(abs(moments_effect)),
        max(abs(derivatives_effect)),
        max(
            abs(
                common["gradient"]
                - refpt["gradient"]
                - moments_effect
                - derivatives_effect
            )
        ),
    )
print("Rust by-product quantiles, equal product weights")
with open(out / "rust_products.csv") as f:
    products = list(csv.DictReader(f))
for k in ["own_elasticity", "cost", "markup", "margin"]:
    print(k, np.quantile([float(x[k]) for x in products], [0, 0.05, 0.5, 0.95, 1]))


def seconds(name):
    match = re.search(
        r"(?:SOLVE_ONLY_SECONDS |solve_seconds=)([\d.]+)",
        (out / (name + ".log")).read_text(),
    )
    return float(match.group(1))


timings = [
    ("stock", 1, [seconds("stock")]),
    ("unified", 1, [seconds(n) for n in ["unified", "unified_run2", "unified_run3"]]),
    ("rust", 1, [seconds(n) for n in ["rust", "rust_run2", "rust_run3"]]),
    ("rust", 4, [seconds("four_run" + str(i)) for i in range(1, 4)]),
]
for name in ("stock", "unified"):
    p = out / f"four_{name}.npz"
    if not p.exists():
        raise FileNotFoundError(
            f"Missing four-worker result {p}. Run bash reference/four.sh first."
        )
    with np.load(p, allow_pickle=False) as f:
        assert f["converged"].item()
        b = np.concatenate([f[k].ravel() for k in ("theta", "beta", "gamma")])
        se = np.sqrt(np.diag(f["covariances"]) / 2407)
        for key, x, limit in [
            ("parameters", b, 1e-4),
            ("se", se, 1e-4),
            ("objective", f["objective"].ravel(), 1e-5),
            ("micro", f["micro"].ravel(), 1e-5),
        ]:
            gap = diff(x, rust[key])
            print(
                "Four workers",
                name,
                key,
                "max gap vs Rust",
                gap,
                "vs serial",
                diff(x, engines[name][key]),
            )
            assert gap < limit, (name, key, gap)
        timings.append((name, 4, [float(f["elapsed"])]))
with open(out / "timings.csv", "w", newline="") as f:
    table = csv.writer(f, lineterminator="\n")
    table.writerow(
        [
            "engine",
            "workers",
            "repetitions",
            "median_seconds",
            "min_seconds",
            "max_seconds",
            "relative_to_rust_same_workers",
            "runs_seconds",
        ]
    )
    base = {n: median(tt) for label, n, tt in timings if label == "rust"}
    for name, n, tt in timings:
        line = [
            name,
            n,
            len(tt),
            median(tt),
            min(tt),
            max(tt),
            median(tt) / base[n],
            " ".join(map(str, tt)),
        ]
        table.writerow(line)
        print(*line)


# Independent checks of the saved post-estimation outputs. No refitting here.
with open(out / "pricing_inference.csv") as f:
    derived = list(csv.DictReader(f))
assert len(derived) == len(products) == 2407
for p, d in zip(products, derived):
    assert (p["market"], p["within_market"]) == (d["year"], d["within_market"])
    for k in ("own_elasticity", "cost", "markup", "margin"):
        assert abs(float(p[k]) - float(d[k])) < 1e-10
    assert (
        float(d["cost_se"]) == float(d["markup_se"])
        and float(d["margin_se"]) > 0
        and float(d["elasticity_se"]) > 0
    )
    assert abs(float(d["cost_se"]) / float(p["price"]) - float(d["margin_se"])) < 1e-12
for name in ("elasticity_se", "cost_se", "margin_se"):
    print(
        "Median parameter uncertainty",
        name,
        np.median([float(d[name]) for d in derived]),
    )
# Compare product SEs with each independent reference fit, using the
# reference program's log-cost Jacobian and its own estimated covariance.
sc_rust = np.array([float(d["cost_se"]) for d in derived])
for name, fit in engines.items():
    d_cost = fit["costs"][:, None] * fit["omega_by_theta_jacobian"].reshape(2407, 13)
    cov = fit["parameter_covariances"].reshape(38, 38)[:13, :13] / 2407
    sc = np.sqrt(np.sum((d_cost @ cov) * d_cost, axis=1))
    gap = diff(sc, sc_rust)
    print("Marginal cost SE max discrepancy vs", name, gap)
    assert gap < (1e-10 if name == "rust" else 1e-4)
for k in (
    "theta",
    "beta",
    "gamma",
    "se",
    "objective",
    "omega_by_theta_jacobian",
    "xi_by_theta_jacobian",
):
    forward_output = out / "forward2.csv"
    vec = next(
        line
        for line in forward_output.read_text().splitlines()
        if line.startswith(k + ",")
    )
    gap = diff(rust[k], np.fromstring(vec.split(",", 1)[1], sep=","))
    print("Forward optimizer vs adjoint", k, gap)
    assert gap < 1e-5
for trial in (2, 3):
    p = out / f"rep{trial}2.npz"
    with np.load(p, allow_pickle=False) as x:
        assert (
            x["converged"].item()
            and diff(x["parameters"].ravel(), engines["unified"]["parameters"]) < 1e-6
        )
