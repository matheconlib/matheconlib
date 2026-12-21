//! Joint automobile estimation. See ../README.md for the timed region and checks.
include!("market.rs");
mod assess;
mod engine;
mod forward;
mod stats;
use engine::{Evaluation, Fit};
extern "C" {
    fn setulb(
        n: i32,
        m: i32,
        x: *mut f64,
        l: *mut f64,
        u: *mut f64,
        nbd: *mut i32,
        f: *mut f64,
        g: *mut f64,
        factr: f64,
        pgtol: f64,
        wa: *mut f64,
        iwa: *mut i32,
        task: *mut i32,
        lsave: *mut i32,
        isave: *mut i32,
        dsave: *mut f64,
        maxls: i32,
        ln_task: *mut i32,
    );
}
struct Step {
    e: Evaluation,
    w: Vec<f64>,
    se: Vec<f64>,
    discrepancy: f64,
    pg: f64,
    code: i32,
    it: usize,
    trace: Vec<(f64, usize, [f64; 16], f64)>,
    seconds: f64,
}
fn stage(engine: &mut Fit, initial: [f64; 16], w: Vec<f64>, pilot: bool) -> (Step, Vec<f64>) {
    let start = Instant::now();
    let pr = engine.design.profile(&w);
    let mut x = initial;
    x[15] /= 10.;
    let mut l = [0.; 16];
    l[15] = 0.0001;
    let mut u = [0.; 16];
    let mut nbd = [0; 16];
    for k in [0, 2, 5, 9, 14, 15] {
        nbd[k] = 1;
    }
    let mut f = 0.;
    let mut g = [0.; 16];
    let mut task = [0; 2];
    let mut ln = [0; 2];
    let mut wa = vec![0.; 2 * 25 * 16 + 11 * 25 * 25 + 5 * 16 + 8 * 25];
    let mut iwa = [0; 48];
    let mut ls = [0; 4];
    let mut is = [0; 44];
    let mut ds = [0.; 29];
    let mut trace = vec![];
    let mut it = 0;
    if !pilot {
        loop {
            unsafe {
                setulb(
                    16,
                    25,
                    x.as_mut_ptr(),
                    l.as_mut_ptr(),
                    u.as_mut_ptr(),
                    nbd.as_mut_ptr(),
                    &mut f,
                    g.as_mut_ptr(),
                    1e-14 / f64::EPSILON,
                    1e-9,
                    wa.as_mut_ptr(),
                    iwa.as_mut_ptr(),
                    task.as_mut_ptr(),
                    ls.as_mut_ptr(),
                    is.as_mut_ptr(),
                    ds.as_mut_ptr(),
                    45,
                    ln.as_mut_ptr(),
                );
            }
            match task[0] {
                3 => {
                    let mut t = x;
                    t[15] *= 10.;
                    let e = engine.eval(t, &pr);
                    let clips = e.costs.iter().filter(|&&c| c <= 0.001).count();
                    trace.push((e.score.obj, clips, t, e.loss));
                    f = e.score.obj / 100.;
                    for j in 0..16 {
                        g[j] = e.grad[j] / 100.;
                    }
                    g[15] *= 10.;
                }
                1 => {
                    it += 1;
                    assert!(it < 300, "iteration limit");
                }
                4 => break,
                _ => panic!("L-BFGS-B failed {task:?}, {it} steps, {f}"),
            }
        }
    }
    let mut t = x;
    t[15] *= 10.;
    if pilot {
        t = initial;
    }
    let e = engine.eval(t, &pr);
    assert!(
        e.costs.iter().all(|&c| c > 0.001 && c.is_finite()),
        "endpoint is clipped"
    );
    let pg = (0..16)
        .filter(|&i| !(nbd[i] == 1 && x[i] <= l[i] + 1e-7 && e.grad[i] > 0.))
        .map(|i| e.grad[i].abs())
        .fold(0., f64::max);
    let next = engine.design.next_weight(&e.delta, &e.costs, &e.score.coef);
    let (dd, dc, discrepancy) = engine.forward(&e);
    assert!(
        discrepancy < 1e-6,
        "forward vs adjoint mismatch {discrepancy}"
    );
    let se = engine
        .design
        .se(&w, &e.delta, &e.costs, &e.score.coef, &dd, &dc);
    (
        Step {
            e,
            w,
            se,
            pg,
            discrepancy,
            code: task[1],
            it,
            trace,
            seconds: start.elapsed().as_secs_f64(),
        },
        next,
    )
}
fn raw(dir: &Path, name: &str, nums: &[f64]) {
    let bytes: Vec<u8> = nums.iter().flat_map(|x| x.to_le_bytes()).collect();
    fs::write(dir.join(format!("{name}.bin")), bytes).unwrap();
}
// Compiled with the same inversion and pricing routines as the native estimator.
// Evaluate on another integration rule, always solving again for delta and costs.
fn values(path: &Path) -> Vec<f64> {
    let data = fs::read(path).unwrap();
    let raw = &data[..];
    assert_eq!(raw.len(), 128);
    raw.chunks_exact(8)
        .map(|c| f64::from_le_bytes(c.try_into().unwrap()))
        .collect()
}
fn recover(args: &[String]) {
    let mut engine = Fit::load(Path::new(&args[1]), 7, false);
    let t: [f64; 16] = values(Path::new(&args[2])).try_into().unwrap();
    let p = engine.design.profile(&engine.design.initial_weight());
    let before = Instant::now();
    let e = engine.eval(t, &p);
    let duration = before.elapsed().as_secs_f64();
    let dir = Path::new(&args[3]);
    fs::create_dir_all(dir).unwrap();
    raw(dir, "theta", &t);
    raw(dir, "delta", &e.delta);
    raw(dir, "costs", &e.costs);
    let min = e.costs.iter().copied().fold(f64::INFINITY, f64::min);
    println!("fixed_tastes_alpha={:.12} max_log_share={:.4e} min_raw_cost={:.8} evaluation_seconds={duration:.9}",t[15], e.loss,min);
    assert!(e.loss < 1e-12 && e.costs.iter().all(|c| c.is_finite()));
}
fn main() {
    let args: Vec<_> = env::args().collect();
    if args.len() == 5 && args[1] == "recover" {
        recover(&args[1..]);
        return;
    }
    assert!(
        matches!(args.len(), 5 | 6),
        "expected DATA OUTPUT WORKERS carry|reset [REFERENCE]"
    );
    let dir = Path::new(&args[1]);
    let dest = Path::new(&args[2]);
    let workers: usize = args[3].parse().unwrap();
    let carry = args[4] == "carry";
    assert!(workers > 0 && (carry || args[4] == "reset"));
    let mut engine = Fit::load(dir, workers, carry);
    let init = if engine.states[0].m.agents.len() == 4096 {
        include_str!("starts4096.csv")
    } else {
        include_str!("starts.csv")
    };
    let starts: Vec<[f64; 16]> = [1, 0]
        .into_iter()
        .map(|k| {
            init.lines()
                .skip(1)
                .map(|l| l.rsplit(',').nth(k).unwrap().parse().unwrap())
                .collect::<Vec<_>>()
                .try_into()
                .unwrap()
        })
        .collect();
    let start = Instant::now();
    let w0 = engine.design.initial_weight();
    let (pilot, w1) = stage(&mut engine, starts[0], w0, true);
    let (one, w2) = stage(&mut engine, starts[1], w1, false);
    let (two, _) = stage(&mut engine, one.e.theta, w2, false);
    let elapsed = start.elapsed().as_secs_f64();
    let steps = [pilot, one, two];
    let mut trace = String::from("stage,evaluation,objective,clips,log_share_error");
    for k in 0..16 {
        trace += &format!(",theta{k}");
    }
    trace += "\n";
    fs::create_dir_all(dest).unwrap();
    for (k, s) in steps.iter().enumerate() {
        let e = &s.e;
        let share = engine
            .states
            .iter()
            .map(|m| audit(&m.m, &e.theta, &e.delta[m.start..m.start + m.c.len()]).0)
            .fold(0., f64::max);
        assert!(share < 1e-12, "scalar log share {share}");
        let clipped = s.trace.iter().filter(|t| t.1 > 0).count();
        let max_loss = s.trace.iter().map(|t| t.3).fold(e.loss, f64::max);
        println!("stage {k}: Q={:.12} alpha={:.12} projected={:.4e} adjoint_gap={:.3e} log_share={share:.3e} max_solve={max_loss:.3e} min_cost={:.9} calls={} clips={clipped} iter={} code={} seconds={:.6}",e.score.obj,e.theta[15],s.pg,s.discrepancy,e.costs.iter().copied().fold(f64::INFINITY,f64::min),s.trace.len(),s.it,s.code,s.seconds);
        for (i, (obj, n, t, err)) in s.trace.iter().enumerate() {
            trace += &format!("{k},{},{obj:.16e},{n},{err:.12e}", i + 1);
            for z in t {
                trace += &format!(",{z:.16e}");
            }
            trace += "\n";
        }
        let folder = dest.join(format!("stage{k}"));
        fs::create_dir_all(&folder).unwrap();
        for d in [Some(folder.as_path()), (k == 2).then_some(dest)]
            .into_iter()
            .flatten()
        {
            raw(d, "theta", &e.theta);
            raw(d, "delta", &e.delta);
            raw(d, "costs", &e.costs);
            raw(d, "W", &s.w);
            raw(d, "coef", &e.score.coef);
            raw(d, "se", &s.se);
            raw(d, "moments", &e.score.moments);
            raw(d, "gradient", &e.grad);
        }
    }
    fs::write(dest.join("trials.csv"), trace).unwrap();
    println!("workers={workers} carry={carry} market_calls={} primal={:.6} profile={:.6} adjoint={:.6} elapsed={elapsed:.9}",engine.states.iter().map(|s|s.counts.evals).sum::<usize>(),engine.times[0],engine.times[1],engine.times[2]);
    if args.len() > 5 {
        assess::check(&steps, &mut engine, Path::new(&args[5]), dest);
    }
}
