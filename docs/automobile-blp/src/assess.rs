//! Read PyBLP reference arrays only after all fitting, inference, and timing.
use super::{fs, sup, Fit, Path, Step};
fn npy(dir: &Path, name: &str) -> Vec<f64> {
    let bytes = fs::read(dir.join(format!("{name}.npy"))).unwrap();
    assert_eq!(&bytes[0..8], b"\x93NUMPY\x01\x00");
    let hlen = u16::from_le_bytes(bytes[8..10].try_into().unwrap()) as usize;
    let hdr = std::str::from_utf8(&bytes[10..10 + hlen]).unwrap();
    assert!(hdr.contains("'<f8'") && hdr.contains("False"));
    let data = &bytes[10 + hlen..];
    assert_eq!(data.len() % 8, 0);
    let v: Vec<_> = data
        .chunks_exact(8)
        .map(|a| f64::from_le_bytes(a.try_into().unwrap()))
        .collect();
    assert!(v.iter().all(|x| x.is_finite()));
    v
}
pub(super) fn check(steps: &[Step], engine: &mut Fit, reference: &Path, dest: &Path) {
    let mut table = String::from("stage,quantity,mode,max_abs_gap,limit,pass\n");
    let mut failures = 0;
    let mut verify = |k: usize, name: &str, mode: &str, d: f64, b: f64| {
        let pass = d <= b;
        if !pass {
            failures += 1;
        }
        table += &format!("{k},{name},{mode},{d:.12e},{b:.4e},{pass}\n");
    };
    let mut estimates = String::from("index,rust,pyblp,absolute_gap,rust_se,pyblp_se,se_gap\n");
    for (k, s) in steps.iter().enumerate() {
        let dir = reference.join(k.to_string());
        let get = |name: &str| npy(&dir, name);
        let w = get("W");
        let coef = [get("beta"), get("gamma")].concat();
        let e = &s.e;
        let ref_obj = get("objective")[0];
        let theta: [f64; 16] = get("theta").try_into().unwrap();
        let se = get("se");
        let delta = get("delta");
        let costs = get("costs");
        let (xi, om) = engine.design.residuals(&e.delta, &e.costs, &e.score.coef);
        let mut eval = |name: &str, d: f64, tol: f64| verify(k, name, "independent", d, tol);
        eval("theta", sup(&e.theta, &theta), 2e-4);
        eval("linear", sup(&e.score.coef, &coef), 2e-4);
        eval(
            "log_cost",
            e.costs
                .iter()
                .zip(&costs)
                .map(|(a, b)| (a.ln() - b.ln()).abs())
                .fold(0., f64::max),
            2e-4,
        );
        eval("delta", sup(&e.delta, &delta), 3e-4);
        eval("cost", sup(&e.costs, &costs), 3e-4);
        eval("xi", sup(&xi, &get("xi")), 2e-4);
        eval("omega", sup(&om, &get("omega")), 2e-4);
        eval("se", sup(&s.se, &se), 2e-3);
        eval("objective", (ref_obj - e.score.obj).abs(), 1e-5);
        let pr = engine.design.profile(&w);
        let fixed = pr.eval(&engine.design, &e.delta, &e.costs);
        verify(k, "objective", "pyblp_W", (fixed.obj - ref_obj).abs(), 1e-6);
        let common = engine.eval(theta, &pr);
        let (dd, dc, err) = engine.forward(&common);
        let recon = engine.design.se(
            &w,
            &common.delta,
            &common.costs,
            &common.score.coef,
            &dd,
            &dc,
        );
        for (name, d, b) in [
            ("delta", sup(&common.delta, &delta), 1e-8),
            ("cost", sup(&common.costs, &costs), 1e-8),
            ("grad", sup(&common.grad, &get("gradient")), 1e-6),
            ("forward_reverse", err, 1e-6),
            ("objective", (common.score.obj - ref_obj).abs(), 1e-7),
            ("se", sup(&recon, &se), 2e-5),
        ] {
            verify(k, name, "pyblp_theta_W", d, b);
        }
        if k == 2 {
            let fit: Vec<_> = e.theta.iter().chain(e.score.coef.iter()).copied().collect();
            let benchmark: Vec<_> = theta.iter().chain(&coef).copied().collect();
            for i in 0..27 {
                estimates += &format!(
                    "{i},{:.16e},{:.16e},{:.10e},{:.16e},{:.16e},{:.10e}\n",
                    fit[i],
                    benchmark[i],
                    (fit[i] - benchmark[i]).abs(),
                    s.se[i],
                    se[i],
                    (s.se[i] - se[i]).abs()
                );
            }
        }
    }
    // Independently check derivatives on every trial with a clipped raw cost.
    for (k, s) in steps.iter().enumerate() {
        let pr = engine.design.profile(&s.w);
        for (i, &(_, nc, t, _)) in s.trace.iter().enumerate().filter(|(_, t)| t.1 > 0) {
            let e = engine.eval(t, &pr);
            assert_eq!(e.costs.iter().filter(|&&c| c <= 0.001).count(), nc);
            let (_, _, err) = engine.forward(&e);
            verify(
                k,
                &format!("clipped_call_{}", i + 1),
                "forward_reverse",
                err,
                1e-6,
            );
        }
    }
    fs::write(dest.join("accuracy.csv"), table).unwrap();
    fs::write(dest.join("estimates.csv"), estimates).unwrap();
    println!("Accuracy gate failures {failures}");
    assert_eq!(failures, 0, "see accuracy.csv");
}
