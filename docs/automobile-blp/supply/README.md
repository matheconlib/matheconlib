# Optional supply diagnostic

Run the build from the automobile benchmark directory.

```sh
bash supply/build.sh "$BUILD_DIR"
mkdir -p "$REPORT_DIR"
VECLIB_MAXIMUM_THREADS=1 "$BUILD_DIR/supply" "$DATA" "$FIT_OUTPUT" "$REPORT_DIR"
```

Requires Apple Accelerate, Rust, a C compiler and Homebrew MPFR/GMP.
`BREW_PREFIX` can override the Homebrew prefix. Parallel execution requires
MPFR thread-local storage. Set `SUPPLY_THREADS=1` for serial execution.

`DATA` contains `blp_products.csv` and `blp_agents.csv`, with either 200 or
4,096 integration rows per market. `FIT_OUTPUT` contains `theta.bin`,
`delta.bin` and `costs.bin` as raw little-endian binary64 arrays.
The optional wrapper `bash supply/check-supply.sh DATA FIT_OUTPUT REPORT_OUTPUT`
also records input hashes and console output, using a temporary build directory.

The executable writes the adaptive screen, fixed ±1% changes, certificate
moves, MPFR certificates, endpoint checks, status and compute timing.
It preserves the benchmark's market scheduling and chronological reporting.
Adaptive bounds use floating-point arithmetic. Certificates use 160-bit
outward-rounded MPFR arithmetic, conditional on stored binary64 primitives.
They do not account for estimation or integration uncertainty. A clean screen
leaves joint moves and prices outside ±50% open.

The second executable replays the selected price changes in four recovered
markets.

```sh
"$BUILD_DIR/actions" "$ORIGINAL_DATA" "$DENSE_DATA" "$REPORT_ROOT"
```

`REPORT_ROOT` must already contain `verified`, `fit4096`, `cross/to4096`,
`cross/to200`, and the four screen folders `supply`, `supply4096`,
`cross/to4096`, `cross/to200`. Output is `cross/price-actions.csv` plus console
counts. The wrapper `actions.sh ORIGINAL_DATA REPORT_ROOT BUILD_DIR` uses
`BUILD_DIR/nodes4096` for the dense data and records `cross/actions.txt`.

The sources retain the calculations used by the archived benchmark and
exclude the unrelated estimation and counterfactual experiments. Builds read
these checked-in source files directly. `market.rs` is shared by both
executables; `screen.rs` implements the adaptive one-price search;
`certificate.rs` and `mpfr.c` implement certificate construction and enclosure.
