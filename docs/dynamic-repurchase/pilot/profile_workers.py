"""Profile serial, by-type and by-solve execution on the common dynamic panel."""
import argparse
import csv
from io import BytesIO
from pathlib import Path
import subprocess

from common import DATA, FD_STEP, KEYS, POINTS, Z, check, objective
import numpy as np


def run(worker, source, mode):
    run = subprocess.run([worker.resolve(), source / 'input.txt', mode],
                         capture_output=True, check=True, timeout=60)
    data = np.loadtxt(BytesIO(run.stdout), delimiter=',')
    expected = np.array([(i, j) for i in range(len(POINTS)) for j in range(5)])
    np.testing.assert_equal(data.shape, (len(expected), 273))
    np.testing.assert_array_equal(data[:, :2], expected)
    if not np.all(np.isfinite(data)) or np.any(data[:, 3] >= 1e-12):
        raise ValueError('Nonfinite output or unconverged fixed point')
    mass = data[:, -208:].reshape(-1, 4, 4, 13)
    np.testing.assert_allclose(mass.sum(3), np.broadcast_to(DATA['weights'], mass.shape[:3]),
                               rtol=0, atol=1e-12)
    np.testing.assert_allclose(data[:, 21:33], np.broadcast_to(np.ravel(DATA['fitted']['shares']),
                               (len(data), 12)), rtol=0, atol=1e-12)
    return data, int(run.stderr)


def compare(source, data):
    refs = np.genfromtxt(source / 'reference.csv', names=True, delimiter=',')
    rows = []
    for i, point in enumerate(POINTS):
        row = refs[i]
        np.testing.assert_array_equal([row['sigma'], row['price_coefficient']], point)
        d = data[5*i:5*i+5, 9:]
        target = np.loadtxt(source / f'point-{i}.txt')
        np.testing.assert_allclose(d[0], target, rtol=0, atol=1e-9)
        gaps = [max(x) for x in np.split(np.abs(d[0] - target), [12, 24, 40, 56])]
        q = objective(d[0, :12], point)
        grad = np.array([(objective(d[2*j+1, :12], point+step) -
                          objective(d[2*j+2, :12], point-step)) / (2*FD_STEP)
                         for j, step in enumerate(np.eye(2)*FD_STEP)])
        g0 = np.array([row['dQ_dsigma'], row['dQ_dprice']])
        np.testing.assert_allclose(q, row['objective'], atol=1e-9, rtol=0)
        np.testing.assert_allclose(grad, g0, atol=1e-6, rtol=0)
        rows.append([i, abs(q-row['objective']), max(abs(grad-g0)), *gaps])
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('worker', type=Path)
    parser.add_argument('source', type=Path)
    parser.add_argument('out', type=Path)
    parser.add_argument('--rounds', type=int, default=12)
    args = parser.parse_args()
    if args.rounds < 1:
        parser.error('specify at least one round')
    # The Rust solver reads the first seven rows and the point coordinates.
    # Check that the GMM calculation in Python matches the same inputs.
    rows = (args.source / 'input.txt').read_text().splitlines()
    expected = [DATA[k] for k in ('price', 'quality', 'nodes', 'weights')]
    expected.extend([DATA['fitted']['shares'], check.NODES, check.WEIGHTS, Z, POINTS])
    for row, arr in zip(rows, expected, strict=True):
        np.testing.assert_array_equal(np.fromstring(row, sep=' '), np.ravel(arr))
    serial = None
    samples = []
    batches = []
    from itertools import permutations
    modes = ('serial', 'types', 'solves')
    orders = list(permutations(modes))
    for rep in range(args.rounds):
        for order, mode in enumerate(orders[rep % len(orders)]):
            data, elapsed = run(args.worker, args.source, mode)
            batches.append([rep, order, mode, elapsed])
            # Round-trip all f64 fields and verify the bits except for the clocks.
            bits = np.column_stack((data[:, :4], data[:, 9:])).view(np.uint64)
            if serial is None:
                serial = bits
                errors = compare(args.source, data)
            np.testing.assert_array_equal(bits, serial)
            for i, j, it, err, *times in data[:, :9]:
                samples.append([rep, order, mode, int(i), int(j), int(it), err, *map(int, times)])
    args.out.mkdir()
    with (args.out / 'batches.csv').open('x', newline='') as fp:
        out = csv.writer(fp, lineterminator='\n')
        out.writerow(['round', 'order', 'mode', 'batch_ns'])
        out.writerows(batches)
    with (args.out / 'profile.csv').open('x', newline='') as fp:
        out = csv.writer(fp, lineterminator='\n')
        out.writerow(['round', 'order', 'mode', 'point', 'perturbation', 'iterations', 'residual',
                      'wall_ns', 'expectations_ns', 'inversion_ns', 'holdings_ns', 'bellman_update_ns'])
        out.writerows(samples)
    with (args.out / 'rust-checks.csv').open('x', newline='') as fp:
        out = csv.writer(fp, lineterminator='\n')
        out.writerow(['point', 'objective_gap', 'gradient_gap', *[k+'_gap' for k in KEYS]])
        out.writerows(errors)
    print('Maximum discrepancies from NumPy (Q, gradient, and five state fields):',
          np.max(np.array(errors)[:, 1:], axis=0))
    for mode in modes:
        times = [s[7:] for s in samples if s[2] == mode and s[4] == 0]
        elapsed = [b[3] for b in batches if b[2] == mode]
        print(mode, 'median batch ms', np.median(elapsed)/1e6, 'median microseconds (wall, expectations, inversion, holdings, Bellman update):',
              np.median(times, axis=0) / 1000)
    print('Verified', len(samples), 'solutions including all gradient perturbations.')


if __name__ == '__main__':
    main()
