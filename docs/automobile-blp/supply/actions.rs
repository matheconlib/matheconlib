include!("market.rs");
// Cross-evaluate the very same price change using each recovered market.
fn main() {
    let args: Vec<_> = env::args().collect();
    let original = Path::new(&args[1]);
    let dense = Path::new(&args[2]);
    let out = Path::new(&args[3]);
    let product_ids: Vec<_> = fs::read_to_string(original.join("blp_products.csv"))
        .unwrap()
        .lines()
        .skip(1)
        .map(|s| s.split(',').nth(2).unwrap().to_owned())
        .collect();
    let panels = [
        supply_load(original, &out.join("verified")),
        supply_load(dense, &out.join("cross/to4096")),
        supply_load(original, &out.join("cross/to200")),
        supply_load(dense, &out.join("fit4096")),
    ];
    let mut lines=String::from("chosen_in,year,row_1based,car_id,firm,price_change_fraction,gain_t200_r200,gain_t200_r4096,gain_t4096_r200,gain_t4096_r4096\n");
    for (source, folder) in ["supply", "cross/to4096", "cross/to200", "supply4096"]
        .iter()
        .enumerate()
    {
        let mut count = 0;
        let mut positive = [0; 4];
        for line in fs::read_to_string(out.join(folder).join("supply-screen.csv"))
            .unwrap()
            .lines()
            .skip(1)
        {
            let cells: Vec<f64> = line.split(',').map(|v| v.parse().unwrap()).collect();
            if cells[4] <= 1e-10 {
                continue;
            }
            let year = cells[0] as usize;
            let y = year - 1971;
            let j = cells[1] as usize - 1;
            let firm = cells[2] as usize;
            let offset: usize = panels[0][..y].iter().map(|m| m.p.len()).sum();
            let cut = cells[3];
            let mut gains = [0.; 4];
            for (k, panel) in panels.iter().enumerate() {
                let m = &panel[y];
                assert_eq!(m.owner[j], firm);
                let zero = vec![0.; m.p.len()];
                let eval = |step: f64| direct(m, &zero, &zero, &[j], step * m.p[j]);
                let g = eval(cut) - eval(0.);
                assert!(g.is_finite());
                if k == source {
                    assert!((g - cells[7]).abs() < 1e-11);
                    assert!(g > 1e-10)
                }
                positive[k] += usize::from(g > 1e-10);
                gains[k] = g;
            }
            lines += &format!(
                "{folder},{year},{},{},{firm},{:.14e},{:.14e},{:.14e},{:.14e},{:.14e}\n",
                j + 1,
                product_ids[offset + j],
                -cut,
                gains[0],
                gains[1],
                gains[2],
                gains[3]
            );
            count += 1;
        }
        println!("{folder} selected {count} moves. Profitable in each cell {positive:?}");
    }
    fs::write(out.join("cross/price-actions.csv"), lines).unwrap();
}
