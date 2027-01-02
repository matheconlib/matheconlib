// Fitted AR(1) benchmark for the four-type fixture in MathEconLib #957.
// All calls start with zero holding values and log odds of the market total.
use std::io::{BufWriter, Write};
use std::sync::mpsc::{channel, Sender, Receiver};
use std::time::Instant;

const T: usize = 4;
const I: usize = 4;
const J: usize = 3;
const N: usize = T * J;
const H: usize = N + 1;
const S: usize = 10;
const BETA: f64 = 0.4;
type Grid = [f64; S];
type Value = [Grid; H];
type Path = [f64; T];
type ByType = [[f64; I]; T];

struct Panel {
    price: [f64; N], quality: [f64; N], taste: [f64; I], weight: [f64; I],
    shares: [f64; N], nodes: [f64; 5], weights: [f64; 5],
}
struct State { x: Path, value: Value }
struct Expected { grid: Grid, future: Value, observed: [[f64; H]; T] }

fn logsum(a: f64, b: f64) -> f64 {
    a.max(b) + (-(a-b).abs()).exp().ln_1p()
}

fn project(p: &Panel, state: &State) -> Expected {
    let x = &state.x;
    let mean = |y: &[f64]| y.iter().sum::<f64>() / y.len() as f64;
    let left = mean(&x[..T-1]);
    let right = mean(&x[1..]);
    let mut xx = 0.;
    let mut xy = 0.;
    for t in 0..T-1 {
        xx += (x[t]-left).powi(2);
        xy += (x[t]-left)*(x[t+1]-right);
    }
    let rho = if xx > 1e-14 { (xy/xx).clamp(-0.95, 0.95) } else { 0. };
    let a = right - rho * left;
    let ss: f64 = (0..T-1).map(|t| (x[t+1]-a-rho*x[t]).powi(2)).sum();
    let sd = (ss / (T-3) as f64).sqrt().max(1e-8);
    let center = a/(1.-rho);
    let radius = 4.*sd/(1.-rho*rho).sqrt();
    let min = x.iter().copied().fold(f64::INFINITY, f64::min);
    let max = x.iter().copied().fold(f64::NEG_INFINITY, f64::max);
    let span = (max-min).max(sd);
    let image = x.map(|v| a+rho*v);
    let lo = (image.iter().copied().fold(min, f64::min)-4.*sd).min((center-radius).max(min-span));
    let hi = (image.iter().copied().fold(max, f64::max)+4.*sd).max((center+radius).min(max+span));
    let step = (hi-lo)/(S-1) as f64;
    let grid = std::array::from_fn(|s| lo+step*s as f64);
    let interpolate = |z: f64| {
        let mut row = [0.; S];
        for q in 0..5 {
            let at = ((a+rho*z+sd*p.nodes[q]-lo)/step).max(0.);
            let j = (at as usize).min(S-2);
            let f = at - j as f64;
            row[j] += (1.-f)*p.weights[q];
            row[j+1] += f*p.weights[q];
        }
        row
    };
    let dot = |a: Grid, b: Grid| a.iter().zip(b).map(|(x,y)| x*y).sum::<f64>();
    let future = grid.map(interpolate);
    let observed = x.map(interpolate);
    Expected { grid, future: state.value.map(|v| future.map(|r| dot(r,v))),
               observed: observed.map(|r| state.value.map(|v| dot(r,v))) }
}

struct Workers {
    send: Vec<Sender<State>>,
    receive: Vec<Receiver<Expected>>,
}
impl Workers {
    fn new<'s, 'e>(scope: &'s std::thread::Scope<'s,'e>, panel: &'s Panel) -> Self {
        let mut pool = Self { send: vec![], receive: vec![] };
        for _ in 0..I {
            let (send, input) = channel::<State>();
            let (output, receive) = channel::<Expected>();
            scope.spawn(move || {
                for state in input {
                    if output.send(project(panel,&state)).is_err() { break; }
                }
            });
            pool.send.push(send); pool.receive.push(receive);
        }
        pool
    }
    fn all(&self, x: ByType, v: &[Value; I]) -> [Expected; I] {
        for i in 0..I {
            self.send[i].send(State { x:x.map(|r| r[i]), value:v[i] }).unwrap();
        }
        std::array::from_fn(|i| self.receive[i].recv().unwrap())
    }
}

struct Solution {
    delta: [f64; N], shares: [f64; N], paths: ByType, purchase: ByType, holdings: [[[f64; H]; I]; T],
    iterations: usize, residual: f64, times: [u128; 4],
}
impl Solution {
    fn flatten(&self) -> Vec<f64> {
        self.delta.iter().chain(&self.shares).chain(self.paths.iter().flatten())
            .chain(self.purchase.iter().flatten()).chain(self.holdings.iter().flatten().flatten()).copied().collect()
    }
}
fn solve(panel: &Panel, pool: Option<&Workers>, sigma: f64, alpha: f64) -> Solution {
    let mut x = [[0.; I]; T];
    for t in 0..T {
        let s: f64 = panel.shares[J*t..J*(t+1)].iter().sum();
        x[t].fill((s/(1.-s)).ln());
    }
    let mu = panel.taste.map(|z| panel.quality.map(|q| sigma*z*q));
    let mut value = [[[0.; S]; H]; I];
    let mut times = [0; 4];
    for iterations in 1..=1000 {
        let start = Instant::now();
        let ev: [Expected; I] = match pool {
            Some(w) => w.all(x,&value),
            None => std::array::from_fn(|i| project(panel,&State{x:x.map(|r| r[i]),value:value[i]}))
        };
        times[0] += start.elapsed().as_nanos();
        let mut mass = [[0.; H]; I];
        let mut flow = [[0.; H]; I];
        for i in 0..I { mass[i][0] = panel.weight[i]; }
        let mut delta = [0.; N];
        let mut shares = [0.; N];
        let mut paths = [[0.; I]; T];
        let mut holdings = [[[0.; H]; I]; T];
        let mut purchase = [[0.; I]; T];
        for t in 0..T {
            let tick = Instant::now();
            let first = t*J;
            holdings[t] = mass;
            let mut keep = [[0.; H]; I];
            let mut scale = [0.; I];
            let mut buy = [[0.; J]; I];
            for i in 0..I {
                for h in 0..=first {
                    keep[i][h] = flow[i][h]+BETA*ev[i].observed[t][h];
                    scale[i] += mass[i][h] * (-logsum(x[t][i],keep[i][h])).exp();
                }
            }
            for j in 0..J {
                let k = first+j;
                let mut denom = 0.;
                for i in 0..I {
                    buy[i][j] = mu[i][k]+BETA*ev[i].observed[t][1+k];
                    denom += scale[i]*buy[i][j].exp();
                }
                delta[k] = panel.shares[k].ln()-denom.ln();
                for i in 0..I {
                    flow[i][1+k] = delta[k]+mu[i][k]-alpha*panel.price[k];
                    buy[i][j] += delta[k];
                }
            }
            for i in 0..I { paths[t][i] = buy[i].iter().copied().reduce(logsum).unwrap(); }
            times[1] += tick.elapsed().as_nanos();
            let tick = Instant::now();
            for i in 0..I {
                let mut buyers = 0.;
                for h in 0..=first {
                    let p = 1./(1.+(keep[i][h]-paths[t][i]).exp());
                    buyers += mass[i][h]*p;
                    mass[i][h] *= 1.-p;
                }
                purchase[t][i] = buyers/panel.weight[i];
                for j in 0..J {
                    let k = first+j;
                    mass[i][1+k] = buyers*(buy[i][j]-paths[t][i]).exp();
                    shares[k] += mass[i][1+k];
                }
            }
            times[2] += tick.elapsed().as_nanos();
        }
        let tick = Instant::now();
        let mut residual = 0_f64;
        for i in 0..I {
            for t in 0..T {
                let dx = paths[t][i]-x[t][i];
                assert!(dx.is_finite());
                residual = residual.max(dx.abs());
                x[t][i] += 0.65*dx;
            }
            for h in 0..H {
                for j in 0..S {
                    let next = logsum(ev[i].grid[j],flow[i][h]+BETA*ev[i].future[h][j]);
                    let dv = next-value[i][h][j];
                    assert!(dv.is_finite());
                    residual = residual.max(dv.abs());
                    value[i][h][j] += 0.65*dv;
                }
            }
        }
        times[3] += tick.elapsed().as_nanos();
        if residual<1e-12 {
            return Solution{delta,shares,paths,purchase,holdings,iterations,residual,times};
        }
    }
    panic!("Nonconvergence at {sigma}, {alpha}")
}
fn main(){
    let args:Vec<_> = std::env::args().collect();
    let raw = std::fs::read_to_string(&args[1]).unwrap();
    let rows: Vec<Vec<f64>> = raw.lines().map(|l| l.split_whitespace().map(|x| x.parse().unwrap()).collect()).collect();
    fn array<const K: usize>(v:&[f64]) -> [f64;K] { v.try_into().unwrap() }
    let p=Panel{price:array(&rows[0]),quality:array(&rows[1]),taste:array(&rows[2]),weight:array(&rows[3]),
                shares:array(&rows[4]),nodes:array(&rows[5]),weights:array(&rows[6])};
    let mode = args[2].as_str();
    assert!(matches!(mode, "serial" | "types" | "solves"));
    assert_eq!(rows[8].len(), 14);
    let mut tasks = vec![];
    let h = 1e-5;
    for pair in rows[8].chunks_exact(2) {
        for (ds, da) in [(0.,0.),(h,0.),(-h,0.),(0.,h),(0.,-h)] {
            tasks.push((pair[0]+ds,pair[1]+da));
        }
    }

    let run = |idx: usize, pool: Option<&Workers>| {
        let (sigma, alpha) = tasks[idx];
        let tick = Instant::now();
        let result = solve(&p, pool, sigma, alpha);
        (idx, tick.elapsed().as_nanos(), result)
    };
    let mut results = Vec::with_capacity(tasks.len());
    let start = Instant::now();
    if mode == "solves" {
        // Each thread takes one complete independent solve. There is no
        // cross-thread reduction of numerical results, only ordered output.
        use std::sync::atomic::{AtomicUsize, Ordering};
        let next = AtomicUsize::new(0);
        std::thread::scope(|scope| {
            let mut workers = vec![];
            for _ in 0..I {
                workers.push(scope.spawn(|| {
                    let mut done = Vec::new();
                    loop {
                        let j = next.fetch_add(1, Ordering::Relaxed);
                        if j >= tasks.len() { break; }
                        done.push(run(j, None));
                    }
                    done
                }));
            }
            for worker in workers {
                results.extend(worker.join().unwrap());
            }
        });
        results.sort_unstable_by_key(|r| r.0);
    } else {
        std::thread::scope(|scope| {
            let pool = (mode == "types").then(|| Workers::new(scope, &p));
            for idx in 0..tasks.len() {
                results.push(run(idx, pool.as_ref()));
            }
        });
    }
    eprintln!("{}", start.elapsed().as_nanos());
    let mut out = BufWriter::new(std::io::stdout().lock());
    for (idx, wall, result) in results {
        let (i, j) = (idx/5, idx%5);
        write!(out,"{i},{j},{},{:.17e},{wall}",result.iterations,result.residual).unwrap();
        for v in result.times {write!(out,",{}",v).unwrap();}
        for v in result.flatten(){write!(out,",{v:.17e}").unwrap();}
        writeln!(out).unwrap();
    }
}
