# Draft mini-roadmap: Potential outcomes

[EC2 prototype and Lean checks](README.md)

## Scope

**PO1 would complete EC2** in the [econometrics roadmap #914](https://github.com/matheconlib/matheconlib/issues/914). The [agreed goal](https://github.com/matheconlib/matheconlib/issues/914#issuecomment-7899227104) is a shared way to evaluate potential outcomes in IV and staggered DiD. I’d like to lead PO1. The other five items are optional and add no prerequisites to #914.

What must the intervention record? In IV, exclusion can justify reducing the intervention to the induced treatment regime. In DiD, the adoption date can matter before treatment begins. In a formula-instrument design, two shock vectors can produce the same instrument but different treatments and outcomes.

## Related work and applications

- The shared potential-outcomes infrastructure should support applications such as [Finite LATE #418](https://github.com/matheconlib/matheconlib/pull/418) and [Staggered DiD #598](https://github.com/matheconlib/matheconlib/pull/598), without depending on their current representations.
- Complement and build on Tetsuya Kaji’s [full-profile model](https://github.com/kajitetsuya/lean-econometrics/blob/ff140bc174646dd47bf62856df7d165b6984e841/Econometrics/Causal/PotentialOutcomes.lean) and [shift-share moment equivalence](https://github.com/kajitetsuya/lean-econometrics/blob/ff140bc174646dd47bf62856df7d165b6984e841/Econometrics/Estimation/ShiftShareIV.lean#L60), crediting reused work without adding a package dependency. Use [`FinDist`](https://github.com/matheconlib/matheconlib/tree/main/MathEconLib/Probability/FinDist) for finite laws.

## Work items and sequence

### Immediate: the shared core

- [ ] **PO1 — Realized responses (EC2).** Share the prototype with Tetsuya and the authors of #418 and #598, then settle the interface in a focused design issue. Prove the substitution identity below. Use #418 and #598 as compatibility examples, without requiring their current APIs. For IV, recover the observed outcome by composing the treatment and outcome responses and selecting at the assigned instrument. For staggered DiD, select by adoption cohort at a fixed date and use consistency at that date to recover the recorded outcome. Check the encouraged complier (outcome 2) and the [anticipation example](https://github.com/matheconlib/matheconlib/issues/914#issuecomment-7895829763) (1 before adoption versus 0 under never-adoption). Keep these checks outside the core.

### Proposed application: nonlinear formula instruments

After PO1, I’d like to work on PO6. I’d prove the centering lemma from PO4 in the same PR, without waiting for a general version.

- [ ] **PO4 — Removing fixed unit baselines.** Under a finite design law $Q$, write $M_w(R)=E_Q[\sum_i w_i(G)R_i(G)]$. Hold the weight functions fixed as $R$ varies. If each unit’s weight has mean zero, adding any fixed baseline $b_i$ to that unit’s response leaves the comparison unchanged. Defer the converse and a shared API until another application needs them.
- [ ] **PO6 — A finite version of Borusyak–Hull recentering.** Let shocks $g$ induce treatment $X_i(g)$. Assume shocks affect outcomes only through treatment and $Y_i(x)=b_i+\beta x$ with a common slope. PO1 gives the response to shocks:

$$
R_i(g)=\mathrm{comp}(Y,X)(g,i)=Y_i(X_i(g))=b_i+\beta X_i(g).
$$

Compute the instrument $Z_i(g)$ separately from the same shocks, using any formula with predetermined inputs fixed. For $N>0$ units and the conditional shock law $Q$, set $w_i(g)=(Z_i(g)-E_Q[Z_i(G)])/N$. Prove $M_w(R)=\beta M_w(X)$. Recover the slope only if $M_w(X)\ne0$.

**PO6 check.** For independent fair bits $A,B$, take $Z=(AB,A+B-AB)$, $X=(A,B)$, $b=(0,1)$ and $\beta=2$. Unit-specific centering gives $M_w(R)/M_w(X)=(1/4)/(1/8)=2$. Subtracting $1/2$ from both instruments instead leaves a residual moment of $1/8$. The result concerns expected moments, not unbiasedness of a realized ratio. Coordinate the linear case with [#445](https://github.com/matheconlib/matheconlib/issues/445).

### Further work as applications arise

These items build on PO1 and are open to collaborators. None is needed for PO6.

- [ ] **PO2 — Reducing the regime.** Use [`Function.FactorsThrough`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Function/Basic.lean#L846) to show that a response can be written as a function of attainable exposures exactly when equal exposures give equal responses for each unit. Compare receipt-only IV with anticipation in DiD.
- [ ] **PO3 — Observed groups.** In a positive-mass group assigned the same regime, use consistency to replace recorded outcomes by the corresponding potential responses in the group mean. Specialize this identity to changes in outcomes across dates, providing a foundation for DiD results such as #598.
- [ ] **PO5 — Randomized exposure.** Under consistency and positive exposure probabilities, prove that the Horvitz–Thompson difference is unbiased for the average across units of the difference in mean responses conditional on each exposure. PO2’s condition gives a fixed exposure contrast. Coordinate with EC3 and [#447](https://github.com/matheconlib/matheconlib/issues/447), items 33–34. The direct proof does not need PO4.

## Planned reusable infrastructure

In `MathEconLib/CausalInference/`, use `Y : R → I → V`, `D : Z → I → R` and `z : I → Z`. Selection and composition use the same unit:

$$
\mathrm{select}(\mathrm{comp}(Y,D),z)(i)
=Y(D(z(i),i),i)
=\mathrm{select}(Y,\mathrm{select}(D,z))(i).
$$

For longitudinal applications, evaluate responses at a specified date or allow the response itself to be a time-indexed trajectory. The core need not prescribe how time enters the application. Allow whole allocations as regimes. Keep probability, consistency and exclusion out of the core.

**Estimands.** Researchers can supply any function of a unit’s responses or the full schedule, such as a three-arm contrast $Y(2)-[Y(0)+Y(1)]/2$ or the nonlinear indicator $\mathbf{1}[Y(2)>Y(0)]$. Define aggregation and identification separately.

**Identification ([EC1 #924](https://github.com/matheconlib/matheconlib/issues/924)).** PO4 asks which shifts a comparison ignores. Point identification requires a feasible model and agreement on the target across *all* models yielding the same observations. Baseline cancellation alone is insufficient.

**Selection on observables (EC7).** EC7 can use PO3’s consistency step within covariate strata and a conditional version of PO4’s balance argument without waiting for either. In a finite model with overlap, [weighting](https://github.com/kajitetsuya/lean-econometrics/blob/ff140bc174646dd47bf62856df7d165b6984e841/Econometrics/Causal/MeanWeighting.lean#L68) by the true propensity score agrees with [standardization](https://github.com/kajitetsuya/lean-econometrics/blob/ff140bc174646dd47bf62856df7d165b6984e841/Econometrics/Causal/MeanSelection.lean#L121). Consistency and conditional mean exchangeability then identify the ATE.

## Citations

- [Imbens and Rubin (2015)](https://doi.org/10.1017/CBO9781139025751); [Ding (2023)](https://arxiv.org/abs/2305.18793); [Imbens and Angrist (1994)](https://doi.org/10.2307/2951620); [Callaway and Sant’Anna (2021)](https://doi.org/10.1016/j.jeconom.2020.12.001).
- [Rosenbaum and Rubin (1983)](https://doi.org/10.1093/biomet/70.1.41); [Aronow and Samii (2017)](https://arxiv.org/abs/1305.6156); [Sävje (2024)](https://doi.org/10.1093/biomet/asad019).
- [Borusyak and Hull (2023)](https://doi.org/10.3982/ECTA19367); [Borusyak, Hull and Jaravel (2025), §3.1](https://doi.org/10.1093/ectj/utae003).
