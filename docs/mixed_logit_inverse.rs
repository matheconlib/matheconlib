// Copyright (c) 2026 Victor H. Aguiar. Released under Apache 2.0.
// Standalone std-only companion to MixedLogitInversion.lean.
// Compile: rustc -O --edition=2021 docs/mixed_logit_inverse.rs -o /tmp/mixed-logit-inverse
// Protocol: LE u64 market/product counts, market-major f64 x and shares (outside
// first). Emit ready byte 1; each f64 sigma returns inside utilities then their
// sigma derivatives. Sigma -1 terminates. Diagnostics go only to stderr.

use std::io::{self, Read, Write};

type Result<T> = std::result::Result<T, String>;

fn read_u64(input: &mut impl Read) -> Result<u64> {
    let mut bytes = [0; 8];
    input
        .read_exact(&mut bytes)
        .map_err(|_| "unexpected end of binary input".to_string())?;
    Ok(u64::from_le_bytes(bytes))
}

fn read_floats(input: &mut impl Read, count: usize) -> Result<Vec<f64>> {
    let mut values = Vec::with_capacity(count);
    for _ in 0..count {
        let value = f64::from_bits(read_u64(input)?);
        if !value.is_finite() {
            return Err("nonfinite input".into());
        }
        values.push(value);
    }
    Ok(values)
}

fn logistic(a: f64) -> f64 {
    if a >= 0.0 {
        1.0 / (1.0 + (-a).exp())
    } else {
        let e = a.exp();
        e / (1.0 + e)
    }
}

fn log_add_exp(a: f64, b: f64) -> f64 {
    a.max(b) + (1.0 + (-(a - b).abs()).exp()).ln()
}

struct Panel {
    markets: usize,
    products: usize,
    x: Vec<f64>,
    shares: Vec<f64>,
    log_ratios: Vec<f64>,
}

fn read_panel(input: &mut impl Read) -> Result<Panel> {
    let markets = read_u64(input)?;
    let products = read_u64(input)?;
    // Divide before multiplying so even hostile u64 headers cannot overflow.
    if markets == 0 || products == 0 || markets > 1_000_000 / products {
        return Err("invalid panel dimensions".into());
    }
    let markets = markets as usize;
    let products = products as usize;
    let x = read_floats(input, markets * products)?;
    let shares = read_floats(input, markets * (products + 1))?;
    let mut log_ratios = Vec::with_capacity(markets * products);
    for m in 0..markets {
        let sb = m * (products + 1);
        let s0 = shares[sb];
        let mut total = 0.0;
        for j in 0..=products {
            let s = shares[sb + j];
            if s <= 0.0 || s >= 1.0 {
                return Err("shares must be strictly between zero and one".into());
            }
            total += s;
        }
        if (total - 1.0).abs() > 1e-12 {
            return Err("market shares do not sum to one".into());
        }
        for j in 0..products {
            if x[m * products + j].abs() > 1.0 {
                return Err("characteristic outside [-1, 1]".into());
            }
            log_ratios.push(shares[sb + j + 1].ln() - s0.ln());
        }
    }
    Ok(Panel {
        markets,
        products,
        x,
        shares,
        log_ratios,
    })
}

fn invert(panel: &Panel, sigma: f64) -> Result<(Vec<f64>, Vec<f64>)> {
    if !sigma.is_finite() || sigma < 0.0 || !(2.0 * sigma).is_finite() {
        return Err("sigma must be finite and nonnegative without overflow".into());
    }
    let n = panel.markets * panel.products;
    let mut delta = Vec::with_capacity(n);
    let mut derivative = Vec::with_capacity(n);
    for m in 0..panel.markets {
        let xb = m * panel.products;
        let sb = m * (panel.products + 1);
        let mut amin: f64 = 0.0;
        let mut amax: f64 = 0.0;
        for j in 0..panel.products {
            let a = sigma * panel.x[xb + j];
            amin = amin.min(a);
            amax = amax.max(a);
        }
        let mut lo = -2.0 * amax;
        let mut hi = -2.0 * amin;
        let mut gamma = 0.0;
        let mut converged = false;
        let mut slope = 0.0;
        let mut numerator = 0.0;
        for _ in 0..80 {
            let p0 = logistic(gamma);
            let mut mass = panel.shares[sb] * p0;
            slope = mass * (1.0 - p0);
            numerator = 0.0;
            for j in 0..panel.products {
                let x = panel.x[xb + j];
                let p = logistic(gamma + 2.0 * sigma * x);
                let w = panel.shares[sb + j + 1] * p * (1.0 - p);
                mass += panel.shares[sb + j + 1] * p;
                slope += w;
                numerator += w * x;
            }
            let residual = mass - 0.5;
            if residual.abs() <= 2e-13 {
                converged = true;
                break;
            }
            if !slope.is_finite() || slope <= 0.0 {
                return Err("degenerate posterior slope".into());
            }
            if residual < 0.0 {
                lo = gamma;
            } else {
                hi = gamma;
            }
            let step = gamma - residual / slope;
            gamma = if lo < step && step < hi {
                step
            } else {
                (lo + hi) / 2.0
            };
        }
        if !converged {
            return Err("posterior inversion did not converge".into());
        }
        if !slope.is_finite() || slope <= 0.0 {
            return Err("degenerate posterior derivative".into());
        }
        let dg = -2.0 * numerator / slope;
        let p0 = logistic(gamma);
        let common = log_add_exp(0.0, gamma);
        for j in 0..panel.products {
            let x = panel.x[xb + j];
            let a = sigma * x;
            let p = logistic(gamma + 2.0 * a);
            let d = panel.log_ratios[xb + j] - log_add_exp(-a, gamma + a) + common;
            let dd = (1.0 - 2.0 * p) * x + (p0 - p) * dg;
            if !d.is_finite() || !dd.is_finite() {
                return Err("nonfinite inversion output".into());
            }
            delta.push(d);
            derivative.push(dd);
        }
    }
    Ok((delta, derivative))
}

fn serve() -> Result<()> {
    let mut input = io::BufReader::new(io::stdin());
    let mut output = io::BufWriter::new(io::stdout());
    let panel = read_panel(&mut input)?;
    output.write_all(&[1]).map_err(|e| e.to_string())?;
    output.flush().map_err(|e| e.to_string())?;
    loop {
        let sigma = f64::from_bits(read_u64(&mut input)?);
        if sigma == -1.0 {
            return Ok(());
        }
        let (delta, derivative) = invert(&panel, sigma)?;
        let mut reply = Vec::with_capacity(16 * delta.len());
        for value in delta.iter().chain(derivative.iter()) {
            reply.extend_from_slice(&value.to_le_bytes());
        }
        output.write_all(&reply).map_err(|e| e.to_string())?;
        output.flush().map_err(|e| e.to_string())?;
    }
}

fn main() {
    if let Err(error) = serve() {
        eprintln!("mixed-logit inversion: {error}");
        std::process::exit(1);
    }
}
