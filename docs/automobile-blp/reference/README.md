# Recreating the reference inputs

The native estimator reads the two automobile CSVs bundled with PyBLP. It does not run Python. This directory preserves the optional PyBLP comparison and the original SciPy integration-rule generator. Their work is separate from native timing.

## Data and environment

Start in the parent directory, docs/automobile-blp, with CPython 3.12.13. Keep the shell variables across the following steps. If the data files are already available, the native benchmark can read their directory directly.

~~~sh
RUN=$(mktemp -d)
python3.12 -m venv "$RUN/venv"
. "$RUN/venv/bin/activate"
python -m pip install -r reference/requirements.txt
DATA=$(python -c 'from pathlib import Path; import pyblp; print(Path(pyblp.data.BLP_PRODUCTS_LOCATION).parent)')
bash bench.sh "$DATA" "$RUN/report" "$RUN/build"
~~~

[PyBLP documents the provenance of both files](https://pyblp.readthedocs.io/en/stable/_api/pyblp.data.html). The native benchmark checks both input hashes before timing. The 200 supplied rows per year have nonunit mass. Leave them as supplied.

The three timing files contain complete solve seconds and the two optimizer histories in summary form. The archived step0, step1 and step2 NPZ files hold the pilot and optimized estimates, weights, residuals and inference arrays from the first run. The [reference driver](refit_reference.py) writes them after timing. They are used for validation only. [checksums.txt](checksums.txt) identifies the archived files. The native check reads contiguous little-endian binary64 arrays from NPY version 1.

## Rerun PyBLP on the same machine

For an independent comparison run three separate PyBLP processes. The structural coefficients, fixed integration draws, clustering, stopping controls and pilot are described in the [main note](../README.md#specification-and-controls). The [pilot file](../examples/pilot.json) supplies the first optimization start after expanding the attributes block and replacing zero start values by 0.01. The [CSV](../src/starts.csv) contains both complete native vectors.

~~~sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
export VECLIB_MAXIMUM_THREADS=1 NUMEXPR_NUM_THREADS=1 BLIS_NUM_THREADS=1
REF="$RUN/local-reference"
mkdir "$REF"
for i in 1 2 3; do
    python reference/refit_reference.py "$DATA/blp_agents.csv" "$RUN/py$i"
    cp "$RUN/py$i/timing.json" "$REF/timing$i.json"
done
cp "$RUN/py1"/step*.npz "$REF/"
REFERENCE_DIR="$REF" bash bench.sh "$DATA" "$RUN/local-report" "$RUN/build"
REFERENCE_DIR="$REF" bash diagnose.sh "$DATA" "$RUN/local-report" "$RUN/build"
~~~

The optional last line needs the [supply dependencies](../supply/README.md). Use a trusted directory with exactly three timing files and the corresponding first-run endpoints. A changed optimizer path can change step-two weights. Inspect the independent and common-input rows in the accuracy CSV before interpreting a discrepancy. Report the observed elapsed times on the machine used for the comparison.

## Generate the richer rule

The [original rule generator](rich_rules.py) uses two scrambled six-dimensional Sobol sequences. A quarter of draws follow the standard normal proposal. Three quarters shift log-income and the intercept shocks by 1.45 and 0.95. The mixture density determines the importance weights. The other four coordinates are unchanged. Income uses year-specific log means and standard deviation 1.72.

~~~sh
PYTHONPATH=reference python -c 'import sys, rich_rules; print(rich_rules.make(sys.argv[1], sys.argv[2], "tilt", 4096, 72931))' "$DATA" "$RUN"
DENSE="$RUN/tilt-4096-72931.csv"
bash diagnose.sh "$DATA" "$RUN/report" "$RUN/build"
bash sensitivity.sh "$DATA" "$RUN/report" "$RUN/build" "$DENSE"
~~~

Use this sequence after the initial native benchmark. If the original diagnostic ran already, skip its repetition. The generator reuses an existing file with the requested name. The sensitivity script checks SHA-256 before fitting and uses the [saved 2,048-node warm start](../src/starts4096.csv). Library versions, architecture and floating-point implementations can change the generated CSV. A hash failure means this is a different integration input. Keep that exercise separate from the recorded comparison.
