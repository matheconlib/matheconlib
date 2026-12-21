"""Compare two independent six-worker fits. No estimation takes place here."""

import csv
import re
import sys
from pathlib import Path
from statistics import median

import numpy as np

directory = Path(sys.argv[1])
destination = Path(__file__).resolve().parents[1] / "results"
rows, baseline = [], {}


def read_rust(i, step):
    file = directory / f"rust{i}-{step}.csv"
    with file.open() as stream:
        return {
            k: np.fromstring(v, sep=",")
            for k, v in (line.split(",", 1) for line in stream)
        }


def check_repetition(engine, key, values, i):
    v = np.asarray(values)
    assert np.isfinite(v).all(), (engine, key)
    if i == 1:
        baseline[engine, key] = v.copy()
    else:
        assert np.array_equal(baseline[engine, key], v), (i, engine, key)


for i in range(1, 6):
    msg = (directory / f"rust{i}.log").read_text()
    match = re.search(r"workers=6 .*?solve_seconds=([.0-9]+)", msg)
    assert match
    with np.load(directory / f"unified{i}.npz", allow_pickle=False) as fit:
        assert fit["version"].item() == "1.3.0+unified.6"
        assert (
            fit["workers"].item() == 6
            and fit["adjoint"].item()
            and fit["persistent"].item()
        )
        for step in (1, 2):
            r = read_rust(i, step)
            prefix = f"step{step}_"
            u = {
                k[len(prefix) :]: fit[k].ravel()
                for k in fit.files
                if k.startswith(prefix)
            }
            assert u["converged"].all() and u["fp_ok"].all()
            assert r["stats"][3] == 0 and np.max(np.abs(r["gradient"])) <= 1e-4
            assert np.max(np.abs(u["gradient"])) <= 1e-4
            r["parameters"] = np.r_[r["theta"], r["beta"], r["gamma"]]
            for tag, fit_data in (("rust", r), ("unified6", u)):
                for k, value in fit_data.items():
                    if k != "stats":
                        check_repetition(tag, prefix + k, value, i)
            record = {
                "pair": i,
                "first": "unified6" if i % 2 else "rust",
                "stage": step,
                "rust_fit_seconds": float(match[1]),
                "unified6_fit_seconds": fit["elapsed"].item(),
                "rust_iterations": int(r["stats"][1]),
                "unified6_iterations": u["optimization_iterations"].item(),
                "rust_evaluations": int(r["stats"][2]),
                "unified6_evaluations": u["objective_evaluations"].item(),
                "rust_objective": r["objective"].item(),
                "unified6_objective": u["objective"].item(),
            }
            for k, limit in (
                ("parameters", 1e-4),
                ("se", 1e-5),
                ("objective", 1e-5),
                ("micro", 1e-6),
                ("tilde_costs", 1e-5),
                ("gradient", 2e-4),
            ):
                assert r[k].shape == u[k].shape
                error = float(np.max(np.abs(r[k] - u[k])))
                assert error < limit, (i, step, k, error)
                record["max_abs_" + k] = error
            rows.append(record)

with (destination / "paired.csv").open("w", newline="") as stream:
    writer = csv.DictWriter(stream, fieldnames=list(rows[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
seconds = {}
for label in ("rust", "unified6"):
    trials = [row[label + "_fit_seconds"] for row in rows if row["stage"] == 2]
    seconds[label] = median(trials)
    print(label, trials, "median", seconds[label])
print("Unified.6 median / Rust median", seconds["unified6"] / seconds["rust"])
print("Final pair", rows[-1])
