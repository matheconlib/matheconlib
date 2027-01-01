/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji, Bo Cowgill
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Limits on inference from indistinguishable laws

When two models generate nearly the same law of the data, no procedure can be reliable for both
unless its answer is imprecise. This file states that principle for confidence regions and
estimators, in finite samples and without asymptotic approximations.

A confidence region is any set-valued function `C` of the data `x`. Its failure probability at a
law `P` with target `t` is `P.real {x | t ∉ C x}`. Coverage is always a statement about one target
at a time. It does not say that the region contains several targets at once, unless a theorem says
so.

## Measurability

No measurability of the region is required. For a set that need not be measurable, `P.real` is the
outer probability. The hypotheses bound the outer probability of failure, which is stronger than
asking for a large outer probability of coverage. An upper bound `α` on the outer probability of an
event gives a measurable event inside its complement with probability at least `1 - α`, by
`exists_measurableSet_subset_compl`. The lower bound for estimators concerns outer probabilities. It
is an ordinary probability statement when the error events are measurable, for example for a
measurable estimator into a metric space with its Borel σ-algebra.

## Main statements

* `measureReal_ediam_lt_edist_le`: if `P` and `Q` differ by at most `d`, a region valid for `t₁`
  under `P` and for `t₂` under `Q` rarely has a diameter below the distance from `t₁` to `t₂`.
* `one_le_measureReal_half_dist_le_add`: under the same condition, an estimator has an error
  of at least half the distance from `t₁` to `t₂` with substantial probability under `P` or `Q`.
* `measureReal_ediam_lt_ediam_le`: a region valid at one law for each target in `S` rarely
  has a smaller diameter than `S`.
* `measureReal_eventually_notMem_le`: failure bounds along a sequence of laws pass to its setwise
  limit, with targets that may move along the sequence.
* `measureReal_isBounded_le`: if the targets escape every bounded set, the region is bounded with
  probability at most `α` at the limit law.
* `exists_measurableSet_subset_compl_pos`: the region is then unbounded with positive probability at
  every law that dominates the limit.

## Implementation notes

The laws in a sequence describe different parameter values in one fixed experiment. The index is
not a sample size.

Closeness is stated as `P.real A ≤ Q.real A + d` for measurable `A`. For probability measures this
says that `P` and `Q` differ by at most `d` on every event, which is the total variation distance in
the convention with values in `[0, 1]`. Mathlib's `MeasureTheory.tvDist` takes values in `[0, 2]`,
so the condition is `MeasureTheory.tvDist P Q / 2 ≤ d`. The limit theorems need only convergence on
each measurable set. `tendsto_measureReal_of_le_add` and `tendsto_measureReal_withDensity` give
sufficient conditions.

## References

* Leon Jay Gleser and Jiunn T. Hwang (1987), "The Nonexistence of 100(1 - α)% Confidence Sets of
  Finite Expected Diameter in Errors-in-Variables and Related Models", *Annals of Statistics* 15(4),
  1351-1362, Theorem 1, [doi:10.1214/aos/1176350597](https://doi.org/10.1214/aos/1176350597).
* Jean-Marie Dufour (1997), "Some Impossibility Theorems in Econometrics with Applications to
  Structural and Dynamic Models", *Econometrica* 65(6), 1365-1387, Proposition 3.1 and Theorems 3.3
  and 3.6, [doi:10.2307/2171740](https://doi.org/10.2307/2171740).

The statements here are variants, not transcriptions. Dufour fixes the target along the sequence
and uses weak convergence with a boundary condition on the acceptance regions. Here the targets may
move, and setwise convergence replaces the boundary condition.

## Tags

confidence region, coverage, weak identification, total variation, impossibility
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MathEconLib.Statistics

variable {X T : Type*} [MeasurableSpace X]

/-- A comparison on measurable sets extends to outer measures of arbitrary sets. -/
private theorem measureReal_le_add {P Q : Measure X} [IsFiniteMeasure P] {d : ℝ}
    (h : ∀ A, MeasurableSet A → P.real A ≤ Q.real A + d) (E : Set X) :
    P.real E ≤ Q.real E + d := by
  calc
    P.real E ≤ P.real (toMeasurable Q E) := measureReal_mono (subset_toMeasurable Q E)
    _ ≤ Q.real (toMeasurable Q E) + d := h _ (measurableSet_toMeasurable Q E)
    _ = Q.real E + d := by rw [measureReal_def, measure_toMeasurable, measureReal_def]

/-- Continuity from below for `Measure.real`, for sets that need not be measurable. -/
private theorem tendsto_measureReal_iUnion {P : Measure X} [IsFiniteMeasure P] {s : ℕ → Set X}
    (hs : Monotone s) : Tendsto (fun n ↦ P.real (s n)) atTop (𝓝 (P.real (⋃ n, s n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hs)

/-! ### Two laws -/

/-- If `P` and `Q` are within `d`, a region that covers `t₁` under `P` and `t₂` under `Q` contains
both targets under `P`, except with probability at most `α₁ + α₂ + d`. -/
theorem measureReal_not_mem_and_mem_le {P Q : Measure X} [IsFiniteMeasure P] {d α₁ α₂ : ℝ}
    (h : ∀ A, MeasurableSet A → P.real A ≤ Q.real A + d) {C : X → Set T} {t₁ t₂ : T}
    (h₁ : P.real {x | t₁ ∉ C x} ≤ α₁) (h₂ : Q.real {x | t₂ ∉ C x} ≤ α₂) :
    P.real {x | ¬ (t₁ ∈ C x ∧ t₂ ∈ C x)} ≤ α₁ + α₂ + d := by
  have hu : {x | ¬ (t₁ ∈ C x ∧ t₂ ∈ C x)} = {x | t₁ ∉ C x} ∪ {x | t₂ ∉ C x} := by
    ext x
    exact not_and_or
  rw [hu]
  linarith [measureReal_union_le (μ := P) {x | t₁ ∉ C x} {x | t₂ ∉ C x},
    measureReal_le_add h {x | t₂ ∉ C x}]

/-- The diameter of the region is below the distance between the two targets with probability at
most `α₁ + α₂ + d`. -/
theorem measureReal_ediam_lt_edist_le [PseudoEMetricSpace T] {P Q : Measure X} [IsFiniteMeasure P]
    {d α₁ α₂ : ℝ} (h : ∀ A, MeasurableSet A → P.real A ≤ Q.real A + d)
    {C : X → Set T} {t₁ t₂ : T} (h₁ : P.real {x | t₁ ∉ C x} ≤ α₁)
    (h₂ : Q.real {x | t₂ ∉ C x} ≤ α₂) :
    P.real {x | Metric.ediam (C x) < edist t₁ t₂} ≤ α₁ + α₂ + d := by
  refine (measureReal_mono fun x hx ↦ ?_).trans (measureReal_not_mem_and_mem_le h h₁ h₂)
  exact fun hm ↦ (Metric.edist_le_ediam_of_mem hm.1 hm.2).not_gt hx

/-- If `P` and `Q` are within `d`, the probability under `P` that the error of an estimator `f`
of `t₁` is at least half the distance from `t₁` to `t₂`, and the same probability under `Q` for
`t₂`, sum to at least `1 - d`. One of them is therefore at least `(1 - d) / 2`. -/
theorem one_le_measureReal_half_dist_le_add [PseudoMetricSpace T] {P Q : Measure X}
    [IsProbabilityMeasure P] {d : ℝ} (h : ∀ A, MeasurableSet A → P.real A ≤ Q.real A + d)
    (f : X → T) (t₁ t₂ : T) :
    1 ≤ P.real {x | dist t₁ t₂ / 2 ≤ dist (f x) t₁} +
      Q.real {x | dist t₁ t₂ / 2 ≤ dist (f x) t₂} + d := by
  have hu : {x | dist t₁ t₂ / 2 ≤ dist (f x) t₁} ∪ {x | dist t₁ t₂ / 2 ≤ dist (f x) t₂} =
      univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    by_contra hx
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hx
    linarith [dist_triangle_left t₁ t₂ (f x)]
  have := measureReal_union_le (μ := P) {x | dist t₁ t₂ / 2 ≤ dist (f x) t₁}
    {x | dist t₁ t₂ / 2 ≤ dist (f x) t₂}
  rw [hu, probReal_univ] at this
  linarith [measureReal_le_add h {x | dist t₁ t₂ / 2 ≤ dist (f x) t₂}]

/-! ### Sequences of laws -/

/-- Suppose the laws `P n` converge to `P₀` on every measurable set and the region covers `τ n`
under `P n` for every `n`, except with probability at most `α`. Then under `P₀` the region misses
all but finitely many of the targets with probability at most `α`.

The failure events need not be measurable and vary with `n`, while convergence is assumed only for
fixed measurable events. The proof covers each failure event by a measurable set of the same
probability and applies convergence to the fixed measurable events `⋂ n ≥ N, F n`. -/
theorem measureReal_eventually_notMem_le {P : ℕ → Measure X} {P₀ : Measure X}
    [∀ n, IsFiniteMeasure (P n)] [IsFiniteMeasure P₀]
    (hP : ∀ A, MeasurableSet A → Tendsto (fun n ↦ (P n).real A) atTop (𝓝 (P₀.real A)))
    {C : X → Set T} {τ : ℕ → T} {α : ℝ} (hC : ∀ n, (P n).real {x | τ n ∉ C x} ≤ α) :
    P₀.real {x | ∀ᶠ n in atTop, τ n ∉ C x} ≤ α := by
  let F n := toMeasurable (P n) {x | τ n ∉ C x}
  let G N := ⋂ n ≥ N, F n
  have hG N : MeasurableSet (G N) :=
    .iInter fun n ↦ .iInter fun _ ↦ measurableSet_toMeasurable _ _
  have hmono : Monotone G := fun i j hij x hx ↦
    mem_iInter₂.mpr fun n hn ↦ mem_iInter₂.mp hx n (hij.trans hn)
  have hsub : {x | ∀ᶠ n in atTop, τ n ∉ C x} ⊆ ⋃ N, G N := by
    intro x hx
    obtain ⟨N, hN⟩ := eventually_atTop.mp hx
    exact mem_iUnion.mpr ⟨N, mem_iInter₂.mpr fun n hn ↦ subset_toMeasurable _ _ (hN n hn)⟩
  have hbound N : P₀.real (G N) ≤ α := by
    refine le_of_tendsto (hP _ (hG N)) (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    calc
      (P n).real (G N) ≤ (P n).real (F n) := measureReal_mono (iInter₂_subset n hn)
      _ = (P n).real {x | τ n ∉ C x} := by
        rw [measureReal_def, measure_toMeasurable, measureReal_def]
      _ ≤ α := hC n
  exact (measureReal_mono hsub).trans (le_of_tendsto'
    (tendsto_measureReal_iUnion hmono) hbound)

/-- A region that covers a fixed target `t` along the sequence also covers it at the limit law. -/
theorem measureReal_notMem_le {P : ℕ → Measure X} {P₀ : Measure X} [∀ n, IsFiniteMeasure (P n)]
    [IsFiniteMeasure P₀]
    (hP : ∀ A, MeasurableSet A → Tendsto (fun n ↦ (P n).real A) atTop (𝓝 (P₀.real A)))
    {C : X → Set T} {t : T} {α : ℝ} (hC : ∀ n, (P n).real {x | t ∉ C x} ≤ α) :
    P₀.real {x | t ∉ C x} ≤ α := by
  simpa only [eventually_const] using measureReal_eventually_notMem_le (τ := fun _ ↦ t) hP hC

/-- If the targets along the sequence leave every bounded set, the region is bounded with
probability at most `α` at the limit law. -/
theorem measureReal_isBounded_le [Bornology T] {P : ℕ → Measure X} {P₀ : Measure X}
    [∀ n, IsFiniteMeasure (P n)] [IsFiniteMeasure P₀]
    (hP : ∀ A, MeasurableSet A → Tendsto (fun n ↦ (P n).real A) atTop (𝓝 (P₀.real A)))
    {C : X → Set T} {τ : ℕ → T} (hτ : Tendsto τ atTop (Bornology.cobounded T)) {α : ℝ}
    (hC : ∀ n, (P n).real {x | τ n ∉ C x} ≤ α) :
    P₀.real {x | Bornology.IsBounded (C x)} ≤ α := by
  refine (measureReal_mono fun x hx ↦ ?_).trans (measureReal_eventually_notMem_le hP hC)
  exact hτ (show (C x)ᶜ ∈ Bornology.cobounded T from Bornology.isBounded_def.mp hx)

/-- If the targets along the sequence converge to `t`, the closure of the region covers `t` at the
limit law, except with probability at most `α`. -/
theorem measureReal_notMem_closure_le [TopologicalSpace T] {P : ℕ → Measure X} {P₀ : Measure X}
    [∀ n, IsFiniteMeasure (P n)] [IsFiniteMeasure P₀]
    (hP : ∀ A, MeasurableSet A → Tendsto (fun n ↦ (P n).real A) atTop (𝓝 (P₀.real A)))
    {C : X → Set T} {τ : ℕ → T} {t : T} (hτ : Tendsto τ atTop (𝓝 t)) {α : ℝ}
    (hC : ∀ n, (P n).real {x | τ n ∉ C x} ≤ α) :
    P₀.real {x | t ∉ closure (C x)} ≤ α := by
  refine (measureReal_mono fun x hx ↦ ?_).trans (measureReal_eventually_notMem_le hP hC)
  exact (hτ.eventually (isClosed_closure.isOpen_compl.mem_nhds hx)).mono
    fun _ h h' ↦ h (subset_closure h')

/-! ### One law with many targets -/

/-- A region that covers each target in an unbounded set `S` under one law is bounded with
probability at most `α`. -/
theorem measureReal_isBounded_le_of_not_isBounded [PseudoMetricSpace T] {P : Measure X}
    [IsFiniteMeasure P] {S : Set T} (hS : ¬ Bornology.IsBounded S) {C : X → Set T} {α : ℝ}
    (hC : ∀ t ∈ S, P.real {x | t ∉ C x} ≤ α) : P.real {x | Bornology.IsBounded (C x)} ≤ α := by
  obtain ⟨c, -⟩ : S.Nonempty := nonempty_iff_ne_empty.mpr fun h ↦ hS (h ▸ Bornology.isBounded_empty)
  have h (n : ℕ) : ∃ t ∈ S, (n : ℝ) < dist t c := by
    by_contra! H
    exact hS (Metric.isBounded_closedBall.subset fun t ht ↦ Metric.mem_closedBall.mpr (H t ht))
  choose τ hτS hτ using h
  refine measureReal_isBounded_le (P := fun _ ↦ P) (fun _ _ ↦ tendsto_const_nhds) (τ := τ) ?_
    fun n ↦ hC _ (hτS n)
  rw [← Metric.comap_dist_right_atTop c, tendsto_comap_iff]
  exact tendsto_atTop_mono (fun n ↦ (hτ n).le) tendsto_natCast_atTop_atTop

/-- If a region covers each target in `S` under one law, its diameter is below that of `S` with
probability at most `2 * α`. The factor comes from covering two targets at once. -/
theorem measureReal_ediam_lt_ediam_le [PseudoEMetricSpace T] {P : Measure X} [IsFiniteMeasure P]
    {S : Set T} {C : X → Set T} {α : ℝ} (hα : 0 ≤ α) (hC : ∀ t ∈ S, P.real {x | t ∉ C x} ≤ α) :
    P.real {x | Metric.ediam (C x) < Metric.ediam S} ≤ 2 * α := by
  rcases eq_or_ne (Metric.ediam S) 0 with h0 | h0
  · simpa [h0] using hα
  obtain ⟨u, humono, hu, hulim⟩ := exists_seq_strictMono_tendsto' (pos_iff_ne_zero.mpr h0)
  have hsub : {x | Metric.ediam (C x) < Metric.ediam S} ⊆ ⋃ n, {x | Metric.ediam (C x) < u n} :=
    fun x hx ↦ mem_iUnion.mpr (hulim.eventually (lt_mem_nhds hx)).exists
  have hmono : Monotone fun n ↦ {x | Metric.ediam (C x) < u n} :=
    fun _ _ hmn _ hx ↦ lt_of_lt_of_le hx (humono.monotone hmn)
  refine (measureReal_mono hsub).trans (le_of_tendsto' (tendsto_measureReal_iUnion hmono)
    fun n ↦ ?_)
  obtain ⟨t, ht, s, hs, hts⟩ : ∃ t ∈ S, ∃ s ∈ S, u n < edist t s := by
    by_contra! H
    exact (Metric.ediam_le H).not_gt (hu n).2
  calc
    P.real {x | Metric.ediam (C x) < u n} ≤ P.real {x | Metric.ediam (C x) < edist t s} :=
      measureReal_mono fun _ hx ↦ lt_trans hx hts
    _ ≤ α + α + 0 := measureReal_ediam_lt_edist_le (fun _ _ ↦ (add_zero _).ge) (hC t ht) (hC s hs)
    _ = 2 * α := by ring

/-! ### Success events -/

/-- If the outer probability of `E` is at most `α`, its complement contains a measurable event with
probability at least `1 - α`. -/
theorem exists_measurableSet_subset_compl {P : Measure X} [IsProbabilityMeasure P] {E : Set X}
    {α : ℝ} (hE : P.real E ≤ α) : ∃ F ⊆ Eᶜ, MeasurableSet F ∧ 1 - α ≤ P.real F := by
  refine ⟨(toMeasurable P E)ᶜ, compl_subset_compl.mpr (subset_toMeasurable P E),
    (measurableSet_toMeasurable P E).compl, ?_⟩
  rw [probReal_compl_eq_one_sub (measurableSet_toMeasurable P E), measureReal_def,
    measure_toMeasurable, ← measureReal_def]
  linarith

/-- If the outer probability of `E` is at most `α < 1` under `P₀`, its complement contains a
measurable event with positive probability under every law that dominates `P₀`. -/
theorem exists_measurableSet_subset_compl_pos {P₀ Q : Measure X} [IsProbabilityMeasure P₀]
    [IsFiniteMeasure Q] (hPQ : P₀ ≪ Q) {E : Set X} {α : ℝ} (hα : α < 1) (hE : P₀.real E ≤ α) :
    ∃ F ⊆ Eᶜ, MeasurableSet F ∧ 0 < Q.real F := by
  obtain ⟨F, hFE, hF, hP⟩ := exists_measurableSet_subset_compl hE
  refine ⟨F, hFE, hF, measureReal_nonneg.lt_of_ne fun h0 ↦ ?_⟩
  have h1 : P₀ F = 0 := hPQ ((measureReal_eq_zero_iff).mp h0.symm)
  rw [measureReal_def, h1, ENNReal.toReal_zero] at hP
  linarith

/-- If two sequences of covered targets tend to `a` and `b` as their sampling laws both converge
setwise to `P₀`, a closed order-connected report contains the whole interval `Icc a b` on a
measurable event of probability at least `1 - 2 * α`. Each sequence has outer failure probability
at most `α`. The sequences may be constant when both targets are compatible with the same law. -/
theorem exists_measurableSet_Icc_subset_of_tendsto
    {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {P Q : ℕ → Measure X} [∀ n, IsFiniteMeasure (P n)] [∀ n, IsFiniteMeasure (Q n)]
    (hp : ∀ A, MeasurableSet A → Tendsto (fun n ↦ (P n).real A) atTop (𝓝 (P₀.real A)))
    (hq : ∀ A, MeasurableSet A → Tendsto (fun n ↦ (Q n).real A) atTop (𝓝 (P₀.real A)))
    {a b α : ℝ} {τ σ : ℕ → ℝ} (ht : Tendsto τ atTop (𝓝 a)) (hs : Tendsto σ atTop (𝓝 b))
    {C : X → Set ℝ} (hc : ∀ x, IsClosed (C x)) (ho : ∀ x, OrdConnected (C x))
    (ha : ∀ n, (P n).real {x | τ n ∉ C x} ≤ α)
    (hb : ∀ n, (Q n).real {x | σ n ∉ C x} ≤ α) :
    ∃ F ⊆ {x | Icc a b ⊆ C x}, MeasurableSet F ∧ 1 - 2 * α ≤ P₀.real F := by
  have hclosure (x) : closure (C x) = C x := (hc x).closure_eq
  have ha' : P₀.real {x | a ∉ C x} ≤ α := by
    simpa only [hclosure] using measureReal_notMem_closure_le hp ht ha
  have hb' : P₀.real {x | b ∉ C x} ≤ α := by
    simpa only [hclosure] using measureReal_notMem_closure_le hq hs hb
  have hbad : P₀.real {x | ¬ (a ∈ C x ∧ b ∈ C x)} ≤ 2 * α := by
    simpa only [add_zero, two_mul] using
      measureReal_not_mem_and_mem_le (d := 0) (fun _ _ ↦ (add_zero _).ge) ha' hb'
  obtain ⟨F, hF, hm, hprob⟩ := exists_measurableSet_subset_compl hbad
  refine ⟨F, fun x hx ↦ ?_, hm, hprob⟩
  have hboth : a ∈ C x ∧ b ∈ C x := by
    simpa only [mem_compl_iff, mem_ofPred_eq, not_not] using hF hx
  exact (ho x).out hboth.1 hboth.2

/-! ### Sufficient conditions for convergence -/

/-- Probability measures whose uniform one-sided gap from `P₀` vanishes converge to `P₀` on every
measurable set. -/
theorem tendsto_measureReal_of_le_add {P : ℕ → Measure X} {P₀ : Measure X}
    [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure P₀] {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ n A, MeasurableSet A → P₀.real A ≤ (P n).real A + δ n) {A : Set X}
    (hA : MeasurableSet A) : Tendsto (fun n ↦ (P n).real A) atTop (𝓝 (P₀.real A)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n ↦ P₀.real A - δ n)
    (h := fun n ↦ P₀.real A + δ n) (by simpa using tendsto_const_nhds.sub hδ)
    (by simpa using tendsto_const_nhds.add hδ) (fun n ↦ ?_) fun n ↦ ?_
  · linarith [h n A hA]
  · have := h n Aᶜ hA.compl
    rw [probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA] at this
    linarith

/-- Scheffé's lemma: probability measures whose densities converge almost everywhere to a
probability density converge on every measurable set. -/
theorem tendsto_measureReal_withDensity {μ : Measure X} {g : ℕ → X → ℝ≥0∞} {g₀ : X → ℝ≥0∞}
    [∀ n, IsProbabilityMeasure (μ.withDensity (g n))] [IsProbabilityMeasure (μ.withDensity g₀)]
    (hg : ∀ n, Measurable (g n)) (hg₀ : Measurable g₀)
    (h : ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 (g₀ x))) {A : Set X} (hA : MeasurableSet A) :
    Tendsto (fun n ↦ (μ.withDensity (g n)).real A) atTop (𝓝 ((μ.withDensity g₀).real A)) := by
  have hint : ∫⁻ x, g₀ x ∂μ ≠ ∞ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ .univ]
    exact measure_ne_top _ _
  have hle n : ∫⁻ x, (g₀ x - g n x) ∂μ ≤ ∫⁻ x, g₀ x ∂μ := lintegral_mono fun x ↦ tsub_le_self
  have hl : Tendsto (fun n ↦ ∫⁻ x, (g₀ x - g n x) ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_lintegral_of_dominated_convergence (μ := μ)
      (F := fun n x ↦ g₀ x - g n x) (f := fun _ ↦ 0) g₀ (fun n ↦ hg₀.sub (hg n))
      (fun n ↦ Eventually.of_forall fun x ↦ tsub_le_self) hint
      (by
        filter_upwards [h, ae_lt_top hg₀ hint] with x hx hfin
        simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := g₀ x)) hx (Or.inl hfin.ne))
  refine tendsto_measureReal_of_le_add (δ := fun n ↦ (∫⁻ x, (g₀ x - g n x) ∂μ).toReal)
    (by simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl)
    (fun n B hB ↦ ?_) hA
  have hn := ((hle n).trans_lt hint.lt_top).ne
  rw [measureReal_def, measureReal_def, ← ENNReal.toReal_add (measure_ne_top _ _) hn]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, hn⟩) ?_
  rw [withDensity_apply _ hB, withDensity_apply _ hB]
  calc
    ∫⁻ x in B, g₀ x ∂μ ≤ ∫⁻ x in B, (g n x + (g₀ x - g n x)) ∂μ :=
      lintegral_mono fun x ↦ le_add_tsub
    _ = ∫⁻ x in B, g n x ∂μ + ∫⁻ x in B, (g₀ x - g n x) ∂μ := lintegral_add_left (hg n) _
    _ ≤ _ := by grw [setLIntegral_le_lintegral B fun x ↦ g₀ x - g n x]

end MathEconLib.Statistics
