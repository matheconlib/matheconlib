"""NumPy interchange/comparison only; all inversions and gradients are Rust.

Seven points and fixed second-stage W are from bc502587a6c1b74143aa57128aedabafc6f31fe2.
Parameter order: six nonzero sigma diagonal entries followed by seven nonzero pi
entries, row-major. Objective is N*g'W*g, jointly profiling linear demand/supply
coefficients; survey residuals are target minus ratio; supply uses log costs.
Every call starts from logit delta (upstream default delta_behavior='first'),
reruns inversion and recovers markups. Rust inversion tolerance is 5e-14 versus
upstream SQUAREM 1e-13. Timings include one scalar objective/analytic gradient,
exclude loading, profiling fixed W, and the separate full-Jacobian audit.
PETRIN_WORKERS defaults to one Rust worker. BLAS uses one thread. The upstream
archive used a different machine. Seven calls are single samples without speed ratios.
"""

import csv
import hashlib
import os
import subprocess
import sys
from pathlib import Path

import numpy as np

repo = Path(os.environ["UNIFIED6_REPO"])
assert (
    subprocess.check_output(
        ["git", "-C", str(repo), "rev-parse", "HEAD"], text=True
    ).strip()
    == "bc502587a6c1b74143aa57128aedabafc6f31fe2"
)
subprocess.run(
    ["git", "-C", str(repo), "diff", "--quiet", "HEAD", "--", "benchmarks", "pyblp"],
    check=True,
)
a = np.load(repo / "benchmarks/petrin-959/work-gradient.npz", allow_pickle=False)
assert a["points"].shape == (7, 13) and a["W"].shape == (73, 73)
if sys.argv[1] == "prepare":
    for line in Path("reference/inputs.sha256").read_text().splitlines():
        digest, name = line.split()
        assert (
            hashlib.sha256(
                (Path(os.environ["PETRIN_DATA"]) / name).read_bytes()
            ).hexdigest()
            == digest
        ), name
    np.savetxt(
        ".local/seven.txt", np.r_[a["points"].ravel(), a["W"].ravel()], fmt="%.17g"
    )
else:
    r = np.loadtxt(".local/seven-raw.csv", delimiter=",")
    q, g = r[:, 2], r[:, 3:16]
    fq, fg = r[:, 16], r[:, 17:30]
    delta, logc = r[:, 30:2437], r[:, 2437:4844]
    fields = [
        "point",
        "rust_seconds",
        "rust_objective",
        "upstream_forward_objective",
        "upstream_adjoint_objective",
        "objective_abs_gap",
        "gradient_max_abs_gap",
        "rust_forward_gradient_max_abs_gap",
        "delta_max_abs_gap",
        "logcost_max_abs_gap",
        "upstream_forward_seconds_other_machine",
        "upstream_adjoint_seconds_other_machine",
    ]
    fields += [f"theta{j}" for j in range(13)]
    fields += [
        f"{prefix}_g{j}"
        for prefix in ("rust", "upstream_forward", "upstream_adjoint")
        for j in range(13)
    ]
    with open("results/seven.csv", "w") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(fields)
        for i in range(7):
            w.writerow(
                [
                    i,
                    r[i, 1],
                    q[i],
                    a["forward_q"][i],
                    a["adjoint_q"][i],
                    abs(q[i] - a["adjoint_q"][i]),
                    max(abs(g[i] - a["adjoint_g"][i])),
                    max(abs(g[i] - fg[i])),
                    max(abs(delta[i] - a["adjoint_delta"][i])),
                    max(abs(logc[i] - a["adjoint_tilde_costs"][i])),
                    a["forward_times"][i, 0],
                    a["adjoint_times"][i, 0],
                    *a["points"][i],
                    *g[i],
                    *a["forward_g"][i],
                    *a["adjoint_g"][i],
                ]
            )
    print(
        "maximum gaps:",
        "objective",
        np.max(abs(q - a["adjoint_q"])),
        "gradient",
        np.max(abs(g - a["adjoint_g"])),
        "delta",
        np.max(abs(delta - a["adjoint_delta"])),
        "logcost",
        np.max(abs(logc - a["adjoint_tilde_costs"])),
    )
    np.testing.assert_allclose(q, a["adjoint_q"], atol=1e-7, rtol=1e-9)
    # Explicit absolute regression ceiling: this is looser than upstream's
    # forward-versus-adjoint check (2e-7 absolute plus 1e-9 relative).
    # Observed cross-implementation discrepancy must be reported, not hidden.
    np.testing.assert_allclose(g, a["adjoint_g"], atol=5e-5, rtol=0)
    np.testing.assert_allclose(g, a["forward_g"], atol=5e-5, rtol=0)
    np.testing.assert_allclose(g, fg, atol=1e-6, rtol=1e-9)
    np.testing.assert_allclose(q, fq, atol=1e-8, rtol=1e-11)
    np.testing.assert_allclose(delta, a["adjoint_delta"], atol=1e-8, rtol=0)
    np.testing.assert_allclose(logc, a["adjoint_tilde_costs"], atol=1e-8, rtol=0)
