use std::time::Instant;
include!("market.rs");
include!("screen.rs");
include!("certificate.rs");
// Every MPFR object is call-local; precision (160 bits) and rounding direction
// are explicit. Concurrent calls require MPFR TLS support.
unsafe extern "C" {
    fn mpfr_buildopt_tls_p() -> std::ffi::c_int;
    fn mpfr_free_cache2(which: std::ffi::c_int);
}
struct SupplyReport {
    scan: String,
    cert: String,
    actions: String,
    checks: String,
    onepct: String,
    flags: usize,
    certified: usize,
    n1: usize,
    firms: std::collections::BTreeSet<(usize, usize)>,
    years: std::collections::BTreeSet<usize>,
    share_error: f64,
    foc_error: f64,
    top: f64,
    log: String,
}
fn supply_market(yi: usize, m: &Market) -> SupplyReport {
    let (mut scan, mut cert, mut actions, mut checks, mut onepct) = (
        String::new(),
        String::new(),
        String::new(),
        String::new(),
        String::new(),
    );
    let (mut flags, mut certified, mut n1) = (0, 0, 0);
    let mut firms = std::collections::BTreeSet::new();
    let mut years = std::collections::BTreeSet::new();
    let (mut share_error, mut foc_error, mut top) = (0_f64, 0_f64, 0_f64);

    let year = 1971 + yi;
    let zero = vec![0.; m.p.len()];
    let q = m.fresh(&zero);
    let margin = m.margins(&zero, &zero);
    let se =
        q.s.iter()
            .zip(&m.s)
            .map(|(s, t)| (s.ln() - t.ln()).abs())
            .fold(0., f64::max);
    let fe = m.residual(&m.foc(&q, &margin));
    assert!(se.is_finite() && fe.is_finite());
    share_error = share_error.max(se);
    foc_error = foc_error.max(fe);
    let gains = sum_moves(m, &q, &margin);
    let count = gains.iter().filter(|&&x| x > 1e-10).count();
    n1 += count;
    for (j, g) in gains.chunks_exact(2).enumerate() {
        for (k, r) in [-0.01, 0.01].iter().enumerate() {
            onepct += &format!("{year},{},{},{r},{:.17e}\n", j + 1, m.owner[j], g[k]);
        }
    }
    let (mut nf, mut nc) = (0, 0);
    for j in 0..m.p.len() {
        let z = rich_slice(m, &q, &margin, j);
        let s = Screen::solve(&z, 1e-11, 0);
        assert!(s.best.is_finite() && s.upper.is_finite());
        top = top.max(s.upper);
        let gain = direct(m, &zero, &zero, &[j], s.arg * z.scale) - z.profit;
        assert!(
            (gain - s.best).abs() < 1e-11,
            "fresh profit disagrees with adaptive search"
        );
        scan += &format!(
            "{year},{},{},{:.17e},{:.17e},{:.17e},{},{gain:.17e}\n",
            j + 1,
            m.owner[j],
            s.arg,
            s.best,
            s.upper,
            s.cells
        );
        if s.best <= 1e-10 {
            continue;
        }
        assert!(gain > 1e-10);
        nf += 1;
        flags += 1;
        firms.insert((year, m.owner[j]));
        years.insert(year);
        let js: Vec<_> = (0..m.p.len())
            .filter(|&k| m.owner[k] == m.owner[j])
            .collect();
        let anchor = movement(m, &q, &m.p, &js, j, -m.p[j] * s.arg);
        let moves = optimize(m, &q, &m.p, &js, &anchor);
        for &(k, d, w) in &moves {
            assert!(w >= 0. && m.p[k] + d > 0.);
            actions += &format!(
                "{year},{},{},{},{d:.17e},{w:.17e}\n",
                j + 1,
                m.owner[j],
                k + 1
            );
        }
        let (lo, imb, bound) = enclose(m, &zero, &js, &moves);
        let net = (lo - (bound * imb).next_up()).next_down();
        let yes = net > 0.;
        if yes {
            certified += 1;
            nc += 1;
        }
        cert += &format!(
            "{year},{},{},{lo:.17e},{imb:.17e},{bound:.17e},{net:.17e},{yes}\n",
            j + 1,
            m.owner[j]
        );
    }
    checks += &format!("{year},{se:.17e},{fe:.17e},{count},{nf},{nc}\n");
    let log = format!("{year}: 1% moves {count}, adaptive flags {nf}, MPFR certificates {nc}");

    SupplyReport {
        scan,
        cert,
        actions,
        checks,
        onepct,
        flags,
        certified,
        n1,
        firms,
        years,
        share_error,
        foc_error,
        top,
        log,
    }
}

fn main() {
    let args: Vec<_> = env::args().collect();
    assert_eq!(args.len(), 4);
    let out = Path::new(&args[3]);
    let ms = supply_load(Path::new(&args[1]), Path::new(&args[2]));
    let mut scan = String::from("year,row_1based,firm,cut,best,upper,cells,direct_gain\n");
    let mut cert = String::from("year,row_1based,firm,lower_revenue,upper_quantity_l1,cost_ceiling,lower_net_gain,certified\n");
    let mut actions =
        String::from("year,anchor_row_1based,firm,changed_row_1based,extra_price,weight\n");
    let mut checks = String::from("year,max_log_share_error,scaled_foc,one_percent_profitable_moves,adaptive_flags,certified_flags\n");
    let mut onepct = String::from("year,row_1based,firm,price_change,gain\n");
    let (mut flags, mut certified, mut n1) = (0, 0, 0);
    let mut firms = std::collections::BTreeSet::new();
    let mut years = std::collections::BTreeSet::new();
    let (mut share_error, mut foc_error, mut top) = (0_f64, 0_f64, 0_f64);
    let requested = env::var("SUPPLY_THREADS")
        .map(|v| {
            v.parse::<usize>()
                .expect("SUPPLY_THREADS must be a positive integer")
        })
        .unwrap_or_else(|_| std::thread::available_parallelism().map_or(1, usize::from));
    assert!(requested > 0);
    let workers = requested.min(ms.len());
    let tls = unsafe { mpfr_buildopt_tls_p() != 0 };
    assert!(
        workers == 1 || tls,
        "parallel MPFR requires a TLS-enabled build; set SUPPLY_THREADS=1"
    );
    // Input loading and report writes are outside this timer. Each market's
    // floating-point evaluation/reduction order is unchanged by scheduling.
    let timer = Instant::now();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let mut reports = std::thread::scope(|scope| {
        let jobs: Vec<_> = (0..workers)
            .map(|_| {
                scope.spawn(|| {
                    let mut rows = Vec::new();
                    loop {
                        let yi = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if yi >= ms.len() {
                            break;
                        }
                        rows.push((yi, supply_market(yi, &ms[yi])));
                    }
                    // Thread-local MPFR transcendental caches must be released by
                    // their owning worker before that worker terminates.
                    unsafe {
                        mpfr_free_cache2(1); // MPFR_FREE_LOCAL_CACHE
                    }
                    rows
                })
            })
            .collect();
        jobs.into_iter()
            .flat_map(|job| job.join().expect("supply worker failed"))
            .collect::<Vec<_>>()
    });
    let compute_seconds = timer.elapsed().as_secs_f64();
    reports.sort_by_key(|r| r.0);
    for (_, r) in reports {
        scan.push_str(&r.scan);
        cert.push_str(&r.cert);
        actions.push_str(&r.actions);
        checks.push_str(&r.checks);
        onepct.push_str(&r.onepct);
        flags += r.flags;
        certified += r.certified;
        n1 += r.n1;
        firms.extend(r.firms);
        years.extend(r.years);
        share_error = share_error.max(r.share_error);
        foc_error = foc_error.max(r.foc_error);
        top = top.max(r.top);
        println!("{}", r.log);
    }
    fs::write(out.join("supply-timing.txt"),format!("compute_seconds={compute_seconds:.9}\nworkers={workers}\nmpfr_tls={tls}\nexcludes=compilation,input_loading,report_writes,console_output\n")).unwrap();
    for (name, text) in [
        ("supply-screen.csv", scan),
        ("supply-certificates.csv", cert),
        ("supply-actions.csv", actions),
        ("supply-checks.csv", checks),
        ("supply-one-percent.csv", onepct),
    ] {
        fs::write(out.join(name), text).unwrap();
    }
    let valid = share_error < 1e-8 && foc_error < 1e-8;
    let status = if !valid {
        "INVALID_ENDPOINT"
    } else if flags > 0 {
        "DETECTED_PROFITABLE_DEVIATIONS"
    } else {
        "NO_DETECTED_DEVIATIONS"
    };
    println!("Supply diagnostic: {status}; {flags}/2217 flagged products, {} firm-years, {} years; {certified}/{flags} MPFR cost-elimination certificates; {n1} profitable +/-1% moves",firms.len(),years.len());
    println!("max log-share error {share_error:.9e}; scaled FOC {foc_error:.9e}; largest numerical adaptive upper bound {top:.9e}");
    println!("Recorded original 200-draw reference: 76 flagged products, 54 firm-years, 19 years; 79 profitable +/-1% moves. New fits need not match these counts.");
    println!("Search range +/-50%, gain threshold 1e-10, adaptive tolerance 1e-11. MPFR treats stored binary64 primitives as exact; scan bounds are floating-point diagnostics. Clean scans leave joint moves and other prices open.");
    fs::write(
        out.join("supply-status.txt"),
        format!("{status}\nflags={flags}\ncertified={certified}\nendpoint_valid={valid}\n"),
    )
    .unwrap();
    assert!(
        valid,
        "saved fit fails share/FOC endpoint gate; see supply-status.txt"
    );
}
