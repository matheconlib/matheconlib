/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Choice.RationalInattention.Optimality
public import MathEconLib.Choice.RationalInattention.Uniqueness
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Removing actions under Shannon information costs

Given one certified default distribution, test a whole retained menu by matching
its partition values on the prior support. A strict separating functional
certifies failure. The construction uses the partition uniqueness result
of Victor H. Aguiar. All payoffs are in units of the positive price per nat.

A retained policy must respect the menu even on null states. Its payoff only
depends on states of positive prior mass.
-/

@[expose] public section
noncomputable section

open MathEconLib.Probability
namespace MathEconLib.Choice.RI

variable {Ω J : Type*} [Fintype Ω] [Fintype J]

/-- The retained actions allow a policy attaining the unrestricted maximum. -/
def SafeMenu (μ : FinDist Ω) (u : Ω → J → ℝ) (R : Set J) : Prop :=
  ∃ p, Optimal μ u p ∧ ∀ ω j, j ∉ R → (p ω).pmf j = 0

/-- The prior factor erases the coordinates for impossible states. -/
def actionColumn (μ : FinDist Ω) (u : Ω → J → ℝ) (j : J) (ω : Ω) : ℝ :=
  μ.pmf ω * Real.exp (u ω j)

variable {μ : FinDist Ω} {u : Ω → J → ℝ} {m : FinDist J}

private lemma profile (n : FinDist J) (ω : Ω) :
    n.expect (actionColumn μ u) ω = μ.pmf ω * partition n (u ω) := by
  simp only [FinDist.expect_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    actionColumn, partition, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _

/-- All optimal default weights solve the same linear equalities, including at ties. -/
theorem certified_iff_column_mean (hm : Certified μ u m) (n : FinDist J) :
    Certified μ u n ↔ n.expect (actionColumn μ u) = m.expect (actionColumn μ u) := by
  rw [certified_iff_partition_eq μ u m n hm]
  constructor
  · intro h
    funext ω
    rw [profile, profile]
    rcases (μ.nonneg ω).eq_or_lt with he | hp
    · rw [← he, zero_mul, zero_mul]
    rw [h ω hp]
  · intro h ω hp
    have e := congrFun h ω
    rw [profile, profile] at e
    exact mul_left_cancel₀ hp.ne' e

/-- Joint deletion is safe exactly when the retained columns reproduce the
certified mean. Only linear feasibility remains once m is known. -/
theorem safeMenu_iff (hm : Certified μ u m) (R : Set J) :
    SafeMenu μ u R ↔ ∃ n : FinDist J, (∀ j, j ∉ R → n.pmf j = 0) ∧
      n.expect (actionColumn μ u) = m.expect (actionColumn μ u) := by
  constructor
  · rintro ⟨p, hp, hr⟩
    refine ⟨μ.finMixture p, ?_, (certified_iff_column_mean hm _).mp
      ((optimal_iff μ u p).mp hp).2⟩
    intro j hj
    rw [FinDist.finMixture_pmf]
    exact Finset.sum_eq_zero fun ω _ ↦ by rw [hr ω j hj, mul_zero]
  · rintro ⟨n, hr, he⟩
    refine ⟨policy n u, policy_optimal μ u n ((certified_iff_column_mean hm n).mpr he), ?_⟩
    intro ω j hj
    change n.pmf j * Real.exp (u ω j) / partition n (u ω) = 0
    rw [hr j hj, zero_mul, zero_div]

/-- A strict score deficit excludes the action from every optimal marginal.
In contrast, a score of one by itself does not force positive use. -/
theorem optimal_zero_of_score_lt (hm : Certified μ u m) {j : J}
    (hj : score μ u m j < 1) {p : Ω → FinDist J} (hp : Optimal μ u p) :
    (μ.finMixture p).pmf j = 0 := by
  have hn := ((optimal_iff μ u p).mp hp).2
  have he := (certified_iff_partition_eq μ u m _ hm).mp hn
  have hs : score μ u (μ.finMixture p) j = score μ u m j :=
    expect_congr_mass μ fun ω hω ↦ by rw [he ω hω]
  exact le_antisymm (le_of_not_gt fun h ↦
    hj.ne (hs.symm.trans (certified_active μ u _ hn j h))) ((μ.finMixture p).nonneg j)

omit [Fintype Ω] in
private lemma attainable_closed (v : J → Ω → ℝ) (R : Set J) :
    IsClosed ((fun n : FinDist J ↦ n.expect v) '' {n | ∀ j, j ∉ R → n.pmf j = 0}) := by
  have hc : IsClosed {n : FinDist J | ∀ j, j ∉ R → n.pmf j = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq ((continuous_apply j).comp continuous_subtype_val) continuous_const
  have cont : Continuous (fun n : FinDist J ↦ n.expect v) :=
    continuous_finsetSum _ fun j _ ↦
      ((continuous_apply j).comp continuous_subtype_val).smul continuous_const
  exact (hc.isCompact.image cont).isClosed

omit [Fintype Ω] in
private lemma attainable_convex (v : J → Ω → ℝ) (R : Set J) :
    Convex ℝ ((fun n : FinDist J ↦ n.expect v) '' {n | ∀ j, j ∉ R → n.pmf j = 0}) := by
  rintro _ ⟨n, hn, rfl⟩ _ ⟨k, hk, rfl⟩ a b ha hb hab
  let t : unitInterval := ⟨a, ha, by linarith⟩
  refine ⟨FinDist.mixture t n k, ?_, ?_⟩
  · intro j hj
    rw [FinDist.mixture_pmf, hn j hj, hk j hj, mul_zero, mul_zero, add_zero]
  · dsimp only
    rw [FinDist.expect_mixture, show (t : ℝ) = a from rfl, show 1 - a = b by linarith]

/-- An unsafe menu has a strict linear witness. Each retained action scores
at most b under f, while the target mean strictly exceeds b. -/
theorem unsafeMenu_iff_separator (hm : Certified μ u m) (R : Set J) :
    ¬ SafeMenu μ u R ↔ ∃ (f : (Ω → ℝ) →L[ℝ] ℝ) (b : ℝ),
      (∀ j ∈ R, f (actionColumn μ u j) ≤ b) ∧ b < f (m.expect (actionColumn μ u)) := by
  classical
  rw [safeMenu_iff hm]
  let v := actionColumn μ u
  constructor
  · intro h
    obtain ⟨f, b, hf, hb⟩ := geometric_hahn_banach_closed_point
      (attainable_convex v R) (attainable_closed v R)
      (show m.expect v ∉ _ from h)
    refine ⟨f, b, fun j hj ↦ (hf (v j) ?_).le, hb⟩
    refine ⟨FinDist.pure j, ?_, FinDist.expect_pure j v⟩
    intro i hi
    rw [FinDist.pure_pmf, ite_eq_right (show j ≠ i from fun e ↦ hi (e ▸ hj))]
  · rintro ⟨f, b, hf, hb⟩ ⟨n, hn, he⟩
    apply hb.not_ge
    rw [← he, FinDist.expect_eq_sum, map_sum]
    have hle := n.expect_mono_of_support (fun j ↦ f (v j)) (fun _ ↦ b) (by
      intro j hj
      have hp := (Finset.mem_filter.mp hj).2
      exact hf j (by_contra fun h ↦ hp.ne' (hn j h)))
    rw [FinDist.expect_const, FinDist.expect_eq_sum] at hle
    simp only [map_smul]
    exact hle

/-- Exactly the optimal unconditional shares of any given product, including
both endpoints. Fixing the share adds a single linear constraint. -/
theorem optimal_share_iff (hm : Certified μ u m) (j : J) (x : ℝ) :
    (∃ p, Optimal μ u p ∧ (μ.finMixture p).pmf j = x) ↔
      ∃ n : FinDist J, n.expect (actionColumn μ u) = m.expect (actionColumn μ u) ∧
        n.pmf j = x := by
  constructor
  · rintro ⟨p, hp, hx⟩
    exact ⟨_, (certified_iff_column_mean hm _).mp ((optimal_iff μ u p).mp hp).2, hx⟩
  · rintro ⟨n, he, hx⟩
    have hn := (certified_iff_column_mean hm n).mpr he
    refine ⟨policy n u, policy_optimal μ u n hn, ?_⟩
    rwa [((certified_iff_fixed_and_entry μ u n).mp hn).1]

/-- An action is unused at every optimum exactly when no matching weights
give it positive mass. This also resolves borderline scores equal to one. -/
theorem always_unused_iff (hm : Certified μ u m) (j : J) :
    (∀ p, Optimal μ u p → (μ.finMixture p).pmf j = 0) ↔
      ¬ ∃ n : FinDist J, n.expect (actionColumn μ u) = m.expect (actionColumn μ u) ∧
        0 < n.pmf j := by
  constructor
  · rintro h ⟨n, he, hp⟩
    obtain ⟨p, ho, hx⟩ := (optimal_share_iff hm j (n.pmf j)).mpr ⟨n, he, rfl⟩
    exact hp.ne' (hx.symm.trans (h p ho))
  · intro h p hp
    exact le_antisymm (le_of_not_gt fun ht ↦ h ⟨μ.finMixture p,
      (certified_iff_column_mean hm _).mp ((optimal_iff μ u p).mp hp).2, ht⟩)
      ((μ.finMixture p).nonneg j)

/-- An action is indispensable exactly when a single linear functional strictly
separates the certified mean from all other action columns. -/
theorem indispensable_iff (hm : Certified μ u m) (j : J) :
    (∀ p, Optimal μ u p → 0 < (μ.finMixture p).pmf j) ↔
      ∃ (f : (Ω → ℝ) →L[ℝ] ℝ) (b : ℝ),
        (∀ i, i ≠ j → f (actionColumn μ u i) ≤ b) ∧
        b < f (m.expect (actionColumn μ u)) := by
  change _ ↔ ∃ (f : (Ω → ℝ) →L[ℝ] ℝ) (b : ℝ),
    (∀ i ∈ {i | i ≠ j}, f (actionColumn μ u i) ≤ b) ∧ _
  rw [← unsafeMenu_iff_separator hm, safeMenu_iff hm]
  constructor
  · rintro h ⟨n, hz, he⟩
    obtain ⟨p, hp, hx⟩ := (optimal_share_iff hm j 0).mpr ⟨n, he, hz j (fun hne ↦ hne rfl)⟩
    exact (h p hp).ne' hx
  · intro h p hp
    by_contra! hle
    refine h ⟨μ.finMixture p, ?_, (certified_iff_column_mean hm _).mp
      ((optimal_iff μ u p).mp hp).2⟩
    intro i hi
    have hij : i = j := by_contra hi
    rw [hij]
    exact le_antisymm hle ((μ.finMixture p).nonneg j)

end MathEconLib.Choice.RI
