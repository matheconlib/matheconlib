/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ForMathlib.Berge
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Kuratowski–Ryll-Nardzewski measurable selection, Berge measurable maximizers

The measurable selection theorem of Kuratowski and Ryll-Nardzewski (1965):
a weakly measurable correspondence with nonempty closed values in a Polish
space (here: a separable complete metric space) admits a measurable selector,
defined at *every* parameter, not merely almost everywhere.

The bridge to Berge's maximum theorem is the metric correction to a common
hazard. Upper hemicontinuity alone does **not** give weak measurability for a
general topological codomain: the lower inverse of an open set need not be
measurable. In a *metric* codomain it does, because every open set is an
`Fσ` (exhaustion by the closed sets `{x | 1/(n+1) ≤ infDist x Uᶜ}`) and upper
hemicontinuity makes the lower inverse of a closed set closed. Hence:

* `WeaklyMeasurable.of_upperHemicontinuous`: an upper hemicontinuous
  correspondence into a metric space, with nonempty values, is weakly
  measurable (Borel parameter space).
* `kuratowski_ryll_nardzewski_measurable_selection`: the KRN theorem.
* `exists_measurable_selection_of_upperHemicontinuous_metric`: an upper
  hemicontinuous nonempty closed-valued correspondence into a Polish space
  has a measurable selector.
* `Berge.exists_measurable_maximizer_selector`: under the hypotheses of
  Berge's maximum theorem with a Polish action space, there is a *measurable*
  maximizer selector `σ`, with `σ θ` feasible and optimal at every `θ`.
  This is the measurable-policy form of Berge used in dynamic programming
  and mechanism design, where an arbitrary choice function is not enough.
* `Berge.measurable_maximizer_selector_and_value_mono_of_subset`: the
  information-order form — enlarging the feasible correspondence (finer
  information, larger menu) weakly raises the Berge value at every
  parameter, and the enlarged problem still has a measurable maximizer.

Exact label: classical mathematics (Kuratowski–Ryll-Nardzewski 1965; Berge
1959/1963), formalized here; no new mathematics is claimed. The non-metric
hazard remains: without a metric (or comparable `Fσ`) structure on the
codomain, upper hemicontinuity does not imply weak measurability, and this
file proves nothing in that generality. Compare the Jankov–von Neumann
uniformization in `MathEconLib.ForMathlib.MeasureTheory.AnalyticUniformization`,
which gives an analytic-σ-algebra-measurable selector for analytic relations
and hence an almost-everywhere Borel selector for a finite measure; KRN here
gives an everywhere Borel selector under weak measurability.

## References

* Kazimierz Kuratowski and Czesław Ryll-Nardzewski, "A general theorem on
  selectors", *Bulletin de l'Académie Polonaise des Sciences* 13 (1965).
* Claude Berge, *Topological Spaces* (1963), Chapter VI.
* Charalambos D. Aliprantis and Kim C. Border, *Infinite Dimensional
  Analysis* (2006), Theorems 17.31 and 18.13.

## Tags

measurable selection, Kuratowski Ryll-Nardzewski, KRN, Berge maximum theorem,
measurable maximizer, measurable policy, weak measurability, Polish space,
information order, value of information
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace MathEconLib

attribute [local instance] Classical.propDecidable

/-- **Weak measurability** of a correspondence: the lower inverse of every
open set — the parameters whose feasible set meets the open set — is
measurable. This is the hypothesis of the Kuratowski–Ryll-Nardzewski
measurable selection theorem. -/
def WeaklyMeasurable {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    (C : Ω → Set X) : Prop :=
  ∀ U : Set X, IsOpen U → MeasurableSet {ω | (C ω ∩ U).Nonempty}

section WeakMeasurabilityOfUpperHemicontinuous

variable {Ω X : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [MetricSpace X] {C : Ω → Set X}

omit [MeasurableSpace Ω] [BorelSpace Ω] in
/-- The lower inverse of a *closed* set under an upper hemicontinuous
correspondence is closed: its complement is the upper inverse of the open
complement. No metric structure is needed for this half. -/
theorem isClosed_hitting_of_upperHemicontinuous (hU : UpperHemicontinuous C)
    {F : Set X} (hF : IsClosed F) :
    IsClosed {ω | (C ω ∩ F).Nonempty} := by
  have h := (upperHemicontinuous_iff_isClosed_compl_preimage_Iic_compl.mp hU) F hF
  have heq : (C ⁻¹' Set.Iic Fᶜ)ᶜ = {ω | (C ω ∩ F).Nonempty} := by
    ext ω
    simp only [mem_compl_iff, mem_preimage, mem_Iic, mem_ofPred_eq]
    constructor
    · intro hsub
      rw [Set.not_subset] at hsub
      obtain ⟨x, hxC, hxF⟩ := hsub
      exact ⟨x, hxC, by simpa using hxF⟩
    · rintro ⟨x, hxC, hxF⟩ hsub
      exact hsub hxC hxF
  rwa [heq] at h

/-- **Metric codomain correction.** An upper hemicontinuous correspondence
with nonempty values into a *metric* space is weakly measurable: an open set
`U` is the countable union of the closed sets
`{x | 1/(n+1) ≤ infDist x Uᶜ}`, and the lower inverse of a closed set is
closed. This fails for general topological codomains, where open sets need
not be `Fσ`; the metric hypothesis is essential, not cosmetic. -/
theorem WeaklyMeasurable.of_upperHemicontinuous (hU : UpperHemicontinuous C)
    (hne : ∀ ω, (C ω).Nonempty) : WeaklyMeasurable C := by
  intro U hUopen
  by_cases hUuniv : U = Set.univ
  · subst hUuniv
    have : {ω | (C ω ∩ Set.univ).Nonempty} = Set.univ := by
      ext ω
      simp [hne ω]
    rw [this]
    exact MeasurableSet.univ
  · have hcompl : Uᶜ.Nonempty := Set.nonempty_compl.mpr hUuniv
    -- Closed exhaustion of the open set `U`.
    set F : ℕ → Set X := fun n => {x | (1 / (n + 1) : ℝ) ≤ Metric.infDist x Uᶜ}
      with hFdef
    have hFclosed : ∀ n, IsClosed (F n) := fun n =>
      isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ)
    have hFsub : ∀ n, F n ⊆ U := by
      intro n x hx
      by_contra hxU
      have h0 : Metric.infDist x Uᶜ = 0 := Metric.infDist_zero_of_mem hxU
      have hpos : (0 : ℝ) < 1 / (n + 1) := by positivity
      exact absurd (hx.trans_eq h0) (not_le.mpr hpos)
    have hexhaust : {ω | (C ω ∩ U).Nonempty} =
        ⋃ n, {ω | (C ω ∩ F n).Nonempty} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨x, hxC, hxU⟩
        have hpos : 0 < Metric.infDist x Uᶜ :=
          (Metric.infDist_pos_iff_notMem_closure hcompl).mp (by
            rw [hUopen.isClosed_compl.closure_eq]
            simpa using hxU)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        exact ⟨n, x, hxC, hn.le⟩
      · rintro ⟨n, x, hxC, hxF⟩
        exact ⟨x, hxC, hFsub n hxF⟩
    rw [hexhaust]
    exact MeasurableSet.iUnion fun n =>
      (isClosed_hitting_of_upperHemicontinuous hU (hFclosed n)).measurableSet

end WeakMeasurabilityOfUpperHemicontinuous

section KuratowskiRyllNardzewski

variable {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompleteSpace X] {C : Ω → Set X}

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]
  [CompleteSpace X] in
/-- Least-index choice among countably many measurable conditions is
measurable: the fiber over the `n`-th value is the `n`-th condition minus the
earlier ones. This is the measurable-choice engine of the KRN proof. -/
private theorem measurable_least_index {u : ℕ → X} {P : Ω → ℕ → Prop}
    [∀ ω, DecidablePred (P ω)]
    (hA : ∀ n, MeasurableSet {ω | P ω n}) (hex : ∀ ω, ∃ n, P ω n) :
    Measurable fun ω => u (Nat.find (hex ω)) := by
  intro s _
  have hfiber : ∀ n, MeasurableSet {ω | Nat.find (hex ω) = n} := by
    intro n
    have heq : {ω | Nat.find (hex ω) = n} =
        {ω | P ω n} ∩ ⋂ m ∈ Set.Iio n, {ω | P ω m}ᶜ := by
      ext ω
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
      rw [Nat.find_eq_iff]
      exact ⟨fun h => ⟨h.1, fun m hm => h.2 m hm⟩,
        fun h => ⟨h.1, fun m hm => h.2 m hm⟩⟩
    rw [heq]
    exact (hA n).inter
      (MeasurableSet.biInter (Set.finite_Iio n).countable
        fun m _ => (hA m).compl)
  have heq : (fun ω => u (Nat.find (hex ω))) ⁻¹' s =
      ⋃ n ∈ {n | u n ∈ s}, {ω | Nat.find (hex ω) = n} := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_ofPred_eq, exists_prop]
    exact ⟨fun h => ⟨Nat.find (hex ω), h, rfl⟩,
      fun ⟨n, hn, hfind⟩ => hfind ▸ hn⟩
  rw [heq]
  exact MeasurableSet.biUnion (Set.to_countable _) fun n _ => hfiber n

/-- One approximation step of the KRN construction, as a definition: the
least dense-sequence point whose `(1/2)^(k+1)`-ball meets `C ω` and which is
close to the previous approximation `g ω`. The junk value `u 0` is used only
where no such index exists, which the hypotheses rule out. -/
private noncomputable def krnStep (u : ℕ → X) (C : Ω → Set X) (k : ℕ)
    (g : Ω → X) (ω : Ω) : X :=
  if h : ∃ n, (C ω ∩ Metric.ball (u n) ((1 / 2) ^ (k + 1))).Nonempty ∧
      dist (u n) (g ω) < (1 / 2) ^ k + (1 / 2) ^ (k + 1) then
    u (Nat.find h)
  else
    u 0

/-- The initial approximation: the least dense-sequence point whose unit
ball meets `C ω`. -/
private noncomputable def krnBase (u : ℕ → X) (C : Ω → Set X) (ω : Ω) : X :=
  if h : ∃ n, (C ω ∩ Metric.ball (u n) 1).Nonempty then
    u (Nat.find h)
  else
    u 0

/-- **Kuratowski–Ryll-Nardzewski measurable selection theorem.** A weakly
measurable correspondence with nonempty closed values in a Polish space
(separable complete metric space) admits a measurable selector defined at
every parameter.

Proof: least-index approximations from a dense sequence, chosen measurably
at each scale `(1/2)^k` and kept within `(1/2)^k + (1/2)^(k+1)` of the
previous approximation; the approximations are Cauchy, their limit is
measurable, and closedness of the values puts the limit inside `C ω`. -/
theorem kuratowski_ryll_nardzewski_measurable_selection
    (hC : WeaklyMeasurable C) (hne : ∀ ω, (C ω).Nonempty)
    (hclosed : ∀ ω, IsClosed (C ω)) :
    ∃ σ : Ω → X, Measurable σ ∧ ∀ ω, σ ω ∈ C ω := by
  by_cases hΩ : Nonempty Ω
  · obtain ⟨ω₀⟩ := hΩ
    obtain ⟨x₀, -⟩ := hne ω₀
    letI : Nonempty X := ⟨x₀⟩
    obtain ⟨u, hu⟩ := @TopologicalSpace.exists_dense_seq X _ _ ⟨x₀⟩
    -- A dense-sequence point within any positive distance of any point.
    have hdense : ∀ (y : X) (ε : ℝ), 0 < ε → ∃ n, dist (u n) y < ε := by
      intro y ε hε
      have hy : y ∈ closure (Set.range u) := by
        rw [hu.closure_range]
        exact Set.mem_univ y
      rw [Metric.mem_closure_iff] at hy
      obtain ⟨z, ⟨n, rfl⟩, hz⟩ := hy ε hε
      exact ⟨n, by rwa [dist_comm] at hz⟩
    -- The approximating measurable functions.
    let g : ℕ → Ω → X := fun k =>
      Nat.rec (motive := fun _ => Ω → X) (krnBase u C)
        (fun k gk => krnStep u C k gk) k
    have hg0 : g 0 = krnBase u C := rfl
    have hgsucc : ∀ k, g (k + 1) = krnStep u C k (g k) := fun _ => rfl
    -- Existence of the least index at the base scale.
    have hexBase : ∀ ω, ∃ n, (C ω ∩ Metric.ball (u n) 1).Nonempty := by
      intro ω
      obtain ⟨y, hy⟩ := hne ω
      obtain ⟨n, hn⟩ := hdense y (1 / 2) (by norm_num)
      exact ⟨n, y, hy, by
        rw [Metric.mem_ball, dist_comm]
        exact hn.trans (by norm_num)⟩
    -- Key properties, by induction on the scale.
    have hprop : ∀ k, Measurable (g k) ∧
        ∀ ω, (C ω ∩ Metric.ball (g k ω) ((1 / 2) ^ k)).Nonempty := by
      intro k
      induction k with
      | zero =>
          constructor
          · have heq : g 0 = fun ω => u (Nat.find (hexBase ω)) := by
              funext ω
              rw [hg0]
              unfold krnBase
              simp only [(hexBase ω), dite_true]
            rw [heq]
            exact measurable_least_index
              (fun n => hC _ Metric.isOpen_ball) hexBase
          · intro ω
            have hfind := Nat.find_spec (hexBase ω)
            have heq : g 0 ω = u (Nat.find (hexBase ω)) := by
              rw [hg0]
              unfold krnBase
              simp only [(hexBase ω), dite_true]
            rw [heq]
            simpa using hfind
      | succ k ih =>
          -- Existence of the least index at scale `k + 1`.
          have hex : ∀ ω, ∃ n,
              (C ω ∩ Metric.ball (u n) ((1 / 2) ^ (k + 1))).Nonempty ∧
              dist (u n) (g k ω) < (1 / 2) ^ k + (1 / 2) ^ (k + 1) := by
            intro ω
            obtain ⟨y, hyC, hyball⟩ := ih.2 ω
            rw [Metric.mem_ball] at hyball
            obtain ⟨n, hn⟩ := hdense y ((1 / 2) ^ (k + 2)) (by positivity)
            refine ⟨n, ⟨y, hyC, ?_⟩, ?_⟩
            · rw [Metric.mem_ball, dist_comm]
              refine hn.trans ?_
              exact pow_lt_pow_right_of_lt_one₀ (show (0:ℝ) < 1/2 by norm_num)
                (show (1:ℝ)/2 < 1 by norm_num) (by omega)
            · calc dist (u n) (g k ω)
                  ≤ dist (u n) y + dist y (g k ω) := dist_triangle _ _ _
                _ < (1 / 2) ^ (k + 2) + (1 / 2) ^ k :=
                    add_lt_add hn hyball
                _ < (1 / 2) ^ k + (1 / 2) ^ (k + 1) := by
                    have h1 : (1 / 2 : ℝ) ^ (k + 2) < (1 / 2) ^ (k + 1) :=
                      pow_lt_pow_right_of_lt_one₀
                        (show (0:ℝ) < 1/2 by norm_num)
                        (show (1:ℝ)/2 < 1 by norm_num) (by omega)
                    linarith
          have heq : g (k + 1) = fun ω => u (Nat.find (hex ω)) := by
            funext ω
            rw [hgsucc k]
            unfold krnStep
            simp only [(hex ω), dite_true]
          constructor
          · rw [heq]
            refine measurable_least_index (u := u) (fun n => ?_) hex
            exact (hC _ Metric.isOpen_ball).inter
              (measurableSet_lt
                ((measurable_const.dist ih.1)) measurable_const)
          · intro ω
            have hfind := (Nat.find_spec (hex ω)).1
            have heqω : g (k + 1) ω = u (Nat.find (hex ω)) := by
              rw [hgsucc k]
              unfold krnStep
              simp only [(hex ω), dite_true]
            rw [heqω]
            exact hfind
    -- Consecutive approximations are geometrically close.
    have hstep : ∀ k ω, dist (g k ω) (g (k + 1) ω) ≤ 4 / 2 / 2 ^ k := by
      intro k ω
      have hex : ∃ n,
          (C ω ∩ Metric.ball (u n) ((1 / 2) ^ (k + 1))).Nonempty ∧
          dist (u n) (g k ω) < (1 / 2) ^ k + (1 / 2) ^ (k + 1) := by
        obtain ⟨y, hyC, hyball⟩ := (hprop k).2 ω
        rw [Metric.mem_ball] at hyball
        obtain ⟨n, hn⟩ := hdense y ((1 / 2) ^ (k + 2)) (by positivity)
        refine ⟨n, ⟨y, hyC, ?_⟩, ?_⟩
        · rw [Metric.mem_ball, dist_comm]
          exact hn.trans (pow_lt_pow_right_of_lt_one₀
            (show (0:ℝ) < 1/2 by norm_num) (show (1:ℝ)/2 < 1 by norm_num)
            (by omega))
        · calc dist (u n) (g k ω)
              ≤ dist (u n) y + dist y (g k ω) := dist_triangle _ _ _
            _ < (1 / 2) ^ (k + 2) + (1 / 2) ^ k := add_lt_add hn hyball
            _ < (1 / 2) ^ k + (1 / 2) ^ (k + 1) := by
                have h1 : (1 / 2 : ℝ) ^ (k + 2) < (1 / 2) ^ (k + 1) :=
                  pow_lt_pow_right_of_lt_one₀ (show (0:ℝ) < 1/2 by norm_num)
                    (show (1:ℝ)/2 < 1 by norm_num) (by omega)
                linarith
      have hfind := (Nat.find_spec hex).2
      have heqω : g (k + 1) ω = u (Nat.find hex) := by
        rw [hgsucc k]
        unfold krnStep
        simp only [hex, dite_true]
      rw [heqω, dist_comm]
      refine hfind.le.trans ?_
      rw [div_pow, one_pow]
      have h2 : (0 : ℝ) < 2 ^ k := by positivity
      rw [show (4 : ℝ) / 2 / 2 ^ k = 2 / 2 ^ k by ring]
      have h3 : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2) ^ k :=
        pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/2 by norm_num)
          (show (1:ℝ)/2 ≤ 1 by norm_num) (by omega)
      have h4 : (1 / 2 : ℝ) ^ k = 1 / 2 ^ k := by
        rw [div_pow, one_pow]
      have h5 : (2 : ℝ) / 2 ^ k = 1 / 2 ^ k + 1 / 2 ^ k := by ring
      linarith
    -- The selector is the pointwise limit.
    refine ⟨fun ω => Filter.limUnder Filter.atTop (fun k => g k ω), ?_, ?_⟩
    · exact measurable_of_tendsto_metrizable (f := g)
        (g := fun ω => Filter.limUnder Filter.atTop (fun k => g k ω))
        (fun k => (hprop k).1)
        (tendsto_pi_nhds.mpr fun ω => (cauchySeq_of_le_geometric_two
          (fun k => hstep k ω)).tendsto_limUnder)
    · intro ω
      set σ := Filter.limUnder Filter.atTop (fun k => g k ω) with hσdef
      have htendsto : Filter.Tendsto (fun k => g k ω) Filter.atTop (𝓝 σ) :=
        (cauchySeq_of_le_geometric_two (fun k => hstep k ω)).tendsto_limUnder
      -- Points of `C ω` at each scale converge to `σ`.
      have hchoice : ∀ k, ∃ y ∈ C ω, dist y (g k ω) < (1 / 2) ^ k := by
        intro k
        obtain ⟨y, hyC, hyball⟩ := (hprop k).2 ω
        exact ⟨y, hyC, Metric.mem_ball.mp hyball⟩
      choose y hyC hydist using hchoice
      have hytendsto : Filter.Tendsto y Filter.atTop (𝓝 σ) := by
        rw [Metric.tendsto_atTop] at htendsto ⊢
        intro ε hε
        obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (half_pos hε)
          (show (1 / 2 : ℝ) < 1 by norm_num)
        obtain ⟨N, hN⟩ := htendsto (ε / 2) (half_pos hε)
        refine ⟨max K N, fun k hk => ?_⟩
        have hkK : K ≤ k := le_trans (le_max_left K N) hk
        have hkN : N ≤ k := le_trans (le_max_right K N) hk
        calc dist (y k) σ
            ≤ dist (y k) (g k ω) + dist (g k ω) σ := dist_triangle _ _ _
          _ < (1 / 2) ^ k + ε / 2 := add_lt_add (hydist k) (hN k hkN)
          _ ≤ (1 / 2) ^ K + ε / 2 := by
              have hpow := pow_le_pow_of_le_one
                (show (0:ℝ) ≤ 1/2 by norm_num)
                (show (1:ℝ)/2 ≤ 1 by norm_num) hkK
              linarith
          _ < ε / 2 + ε / 2 := by linarith [hK]
          _ = ε := add_halves ε
      change σ ∈ C ω
      exact (hclosed ω).mem_of_tendsto hytendsto
        (Filter.Eventually.of_forall hyC)
  · -- Empty parameter space: every function is measurable, vacuously a selector.
    have hEmpty : IsEmpty Ω := ⟨fun ω => hΩ ⟨ω⟩⟩
    refine ⟨fun ω => (@IsEmpty.false Ω hEmpty ω).elim, ?_,
      fun ω => (@IsEmpty.false Ω hEmpty ω).elim⟩
    intro s _
    have : (fun ω : Ω => ((@IsEmpty.false Ω hEmpty ω).elim : X)) ⁻¹' s = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω _ => @IsEmpty.false Ω hEmpty ω
    rw [this]
    exact MeasurableSet.empty

end KuratowskiRyllNardzewski

section UpperHemicontinuousSelector

variable {Ω X : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompleteSpace X] {C : Ω → Set X}

/-- **Measurable selection for upper hemicontinuous correspondences into a
Polish space.** Upper hemicontinuity plus nonempty closed values gives an
everywhere-defined measurable selector, via weak measurability in the metric
codomain (`WeaklyMeasurable.of_upperHemicontinuous`) and
Kuratowski–Ryll-Nardzewski. Compactness of the values is not needed. -/
theorem exists_measurable_selection_of_upperHemicontinuous_metric
    (hU : UpperHemicontinuous C) (hne : ∀ ω, (C ω).Nonempty)
    (hclosed : ∀ ω, IsClosed (C ω)) :
    ∃ σ : Ω → X, Measurable σ ∧ ∀ ω, σ ω ∈ C ω :=
  kuratowski_ryll_nardzewski_measurable_selection
    (WeaklyMeasurable.of_upperHemicontinuous hU hne) hne hclosed

end UpperHemicontinuousSelector

section BergeMeasurableMaximizer

variable {Θ X : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompleteSpace X]
  {C : Θ → Set X} {f : Θ → X → ℝ}

/-- **Berge measurable maximizer selector.** Under the hypotheses of Berge's
maximum theorem — hemicontinuous feasible correspondence with nonempty
compact values, jointly continuous objective — with a Polish action space,
there is a measurable maximizer selector: a measurable policy `σ` that is
feasible and optimal at every parameter, attaining the Berge value
`maxValue C f θ = f θ (σ θ)`.

This is the form dynamic programming and mechanism design need: the greedy /
optimal policy can be chosen measurably in the state or type, so it can be
composed with kernels and integrated. An arbitrary choice function, which is
all pointwise attainment gives, does not suffice for that. -/
theorem Berge.exists_measurable_maximizer_selector
    (hC : ∀ θ, IsCompact (C θ)) (hCne : ∀ θ, (C θ).Nonempty)
    (hf : Continuous fun p : Θ × X => f p.1 p.2)
    (hU : UpperHemicontinuous C) (hL : LowerHemicontinuous C) :
    ∃ σ : Θ → X, Measurable σ ∧
      (∀ θ, σ θ ∈ Berge.argmaxSet C f θ) ∧
      ∀ θ, Berge.maxValue C f θ = f θ (σ θ) := by
  obtain ⟨σ, hσmeas, hσmem⟩ :=
    exists_measurable_selection_of_upperHemicontinuous_metric
      (C := Berge.argmaxSet C f)
      (Berge.upperHemicontinuous_argmaxSet hC hCne hf hU hL)
      (fun θ => Berge.argmaxSet_nonempty (hC θ) (hCne θ) hf)
      (fun θ => (Berge.isCompact_argmaxSet (hC θ) hf).isClosed)
  exact ⟨σ, hσmeas, hσmem,
    fun θ => Berge.maxValue_eq_of_mem_argmaxSet (hC θ) (hCne θ) hf (hσmem θ)⟩

/-- **Berge information order with measurable maximizer.** Enlarging the
feasible correspondence pointwise — finer information, a larger menu, a
relaxed constraint — weakly raises the Berge value at every parameter, and
the enlarged problem admits a measurable maximizer selector attaining the
raised value. The value comparison needs only the enlarged correspondence to
be compact-valued; measurability of the selector needs the full Berge
hypotheses on the enlarged problem. -/
theorem Berge.measurable_maximizer_selector_and_value_mono_of_subset
    {C' : Θ → Set X} (hsub : ∀ θ, C θ ⊆ C' θ)
    (hC : ∀ θ, IsCompact (C θ)) (hCne : ∀ θ, (C θ).Nonempty)
    (hC' : ∀ θ, IsCompact (C' θ)) (hC'ne : ∀ θ, (C' θ).Nonempty)
    (hf : Continuous fun p : Θ × X => f p.1 p.2)
    (hU' : UpperHemicontinuous C') (hL' : LowerHemicontinuous C') :
    (∀ θ, Berge.maxValue C f θ ≤ Berge.maxValue C' f θ) ∧
      ∃ σ : Θ → X, Measurable σ ∧
        (∀ θ, σ θ ∈ Berge.argmaxSet C' f θ) ∧
        ∀ θ, Berge.maxValue C' f θ = f θ (σ θ) := by
  refine ⟨fun θ => ?_,
    Berge.exists_measurable_maximizer_selector hC' hC'ne hf hU' hL'⟩
  obtain ⟨x, hx⟩ := Berge.argmaxSet_nonempty (hC θ) (hCne θ) hf
  rw [Berge.maxValue_eq_of_mem_argmaxSet (hC θ) (hCne θ) hf hx]
  exact Berge.le_maxValue (hC' θ) (hC'ne θ) hf (hsub θ hx.1)

end BergeMeasurableMaximizer

end MathEconLib
