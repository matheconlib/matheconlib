/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Decision.LeastFavorablePrior
public import MathEconLib.Decision.Reconstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Le Cam deficiency

The first argument is the target experiment and the second the available one.
A decoder maps available reports back to target reports. Its budget is uniform
over states. We use total variation equal to half the L1 distance and payoffs
in [0,1]. A least-favorable prior reduces the problem to the fixed-prior
randomization theorem. Both the decoder and the economic witness are attained.

See Mariucci, *Le Cam theory on the comparison of statistical models*,
[Theorem 2.7 and §2.1](https://arxiv.org/abs/1605.03301), for the decision
interpretation and transfer of rules. Here the spaces are finite and the
budget inequality is weak, including at zero.
-/

@[expose] public section

namespace MathEconLib.Decision

open MathEconLib.Probability

variable {Θ Y Z W A : Type*} [Fintype Θ] [Fintype Y] [Fintype Z] [Fintype W]

/-- Statewise total variation between the target and the decoded experiment. -/
noncomputable def rowError (P : Θ → FinDist Y) (Q : Θ → FinDist Z)
    (K : Z → FinDist Y) (t : Θ) : ℝ :=
  (∑ y, |(P t).pmf y - (FinDist.finMixture (Q t) K).pmf y|) / 2

/-- Least uniform error budget for simulating target P from available Q. -/
noncomputable def deficiency (P : Θ → FinDist Y) (Q : Θ → FinDist Z) : ℝ :=
  sInf {d : ℝ | ∃ K : Z → FinDist Y, ∀ t, rowError P Q K t ≤ d}

/-- A statewise certificate controls any prior, with no support restriction. -/
theorem reconstructionError_le_of_rowError_le (π : FinDist Θ) (P : Θ → FinDist Y)
    (Q : Θ → FinDist Z) (K : Z → FinDist Y) {d : ℝ} (h : ∀ t, rowError P Q K t ≤ d) :
    reconstructionError π P Q K ≤ d := by
  exact (π.expect_mono (rowError P Q K) (fun _ ↦ d) h).trans_eq (π.expect_const d)

variable [Nonempty Θ] [Nonempty Y]

private theorem robust_decoder (P : Θ → FinDist Y) (Q : Θ → FinDist Z) :
    ∃ K : Z → FinDist Y, ∃ π : FinDist Θ, ∀ L : Z → FinDist Y,
      ∀ t, rowError P Q K t ≤ reconstructionError π P Q L := by
  let rows : Set (Y → ℝ) := {p | (∀ y, 0 ≤ p y) ∧ ∑ y, p y = 1}
  let X : Set (Z → Y → ℝ) := Set.univ.pi fun _ ↦ rows
  have nx : X.Nonempty := ⟨fun _ ↦ (FinDist.uniform : FinDist Y).pmf,
    fun _ _ ↦ (FinDist.uniform : FinDist Y).property⟩
  have cr : Convex ℝ rows := by
    intro p hp q hq a b ha hb hab
    constructor
    · intro y
      exact add_nonneg (mul_nonneg ha (hp.1 y)) (mul_nonneg hb (hq.1 y))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hp.2, hq.2, mul_one, hab]
  have cx : Convex ℝ X := convex_pi fun _ _ ↦ cr
  have kr : IsCompact rows :=
    isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace (FinDist Y))
  have kx : IsCompact X := isCompact_univ_pi fun _ ↦ kr
  let loss := fun t (k : Z → Y → ℝ) ↦
    (∑ y, |(P t).pmf y - ∑ z, (Q t).pmf z * k z y|) / 2
  have cv (t : Θ) : ConvexOn ℝ X (loss t) := by
    refine ⟨cx, ?_⟩
    intro k _ l _ a b ha hb hab
    simp only [loss, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← mul_div_assoc,
      ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply div_le_div_of_nonneg_right _ zero_le_two
    apply Finset.sum_le_sum
    intro y _
    have h : (∑ z, (Q t).pmf z * (a * k z y + b * l z y)) =
        a * (∑ z, (Q t).pmf z * k z y) + b * (∑ z, (Q t).pmf z * l z y) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h]
    have e (p u v : ℝ) : p - (a * u + b * v) = a * (p - u) + b * (p - v) := by
      rw [show b = 1 - a by linarith]
      ring
    rw [e]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  obtain ⟨k, hk, π, hs⟩ := exists_leastFavorablePrior nx cx kx loss
    (fun t ↦ by unfold loss; fun_prop) cv
  exact ⟨fun z ↦ ⟨k z, hk z (Set.mem_univ z)⟩, π, fun L t ↦
    hs (fun z ↦ (L z).pmf) (fun z _ ↦ (L z).property) t⟩

/-- A single decoder works simultaneously for all states. A least-favorable
prior and one menu indexed by target reports certify that no smaller budget works. -/
theorem deficiency_attained (P : Θ → FinDist Y) (Q : Θ → FinDist Z) :
    ∃ K : Z → FinDist Y, (∀ t, rowError P Q K t ≤ deficiency P Q) ∧
      ∃ π : FinDist Θ, ∃ v : Y → Θ → ℝ, v ∈ Set.Icc 0 1 ∧
        decisionValue π P v - decisionValue π Q v = deficiency P Q := by
  obtain ⟨K, π, h⟩ := robust_decoder P Q
  obtain ⟨L, v, hv, he⟩ := exists_reconstructionError_eq_decisionValue_sub π P Q
  have least : IsLeast {d : ℝ | ∃ R : Z → FinDist Y, ∀ t, rowError P Q R t ≤ d}
      (reconstructionError π P Q L) := by
    refine ⟨⟨K, h L⟩, ?_⟩
    rintro d ⟨R, hR⟩
    rw [he]
    exact (decisionValue_sub_le_reconstructionError π P Q R v hv).trans
      (reconstructionError_le_of_rowError_le π P Q R hR)
  unfold deficiency
  rw [least.csInf_eq]
  exact ⟨K, h L, π, v, hv, he.symm⟩

/-- Every prior and finite unit-interval decision menu obey the same bound. -/
theorem decisionValue_sub_le_deficiency [Fintype A] [Nonempty A]
    (π : FinDist Θ) (P : Θ → FinDist Y) (Q : Θ → FinDist Z)
    (v : A → Θ → ℝ) (hv : v ∈ Set.Icc 0 1) :
    decisionValue π P v - decisionValue π Q v ≤ deficiency P Q := by
  obtain ⟨K, hK, _⟩ := deficiency_attained P Q
  exact (decisionValue_sub_le_reconstructionError π P Q K v hv).trans
    (reconstructionError_le_of_rowError_le π P Q K hK)

/-- The uniform decoder budget is equivalent to testing every prior.
It suffices to use menus with one action per target report. -/
theorem deficiency_le_iff_all_priors (P : Θ → FinDist Y) (Q : Θ → FinDist Z) (d : ℝ) :
    deficiency P Q ≤ d ↔ ∀ π : FinDist Θ, ∀ v : Y → Θ → ℝ, v ∈ Set.Icc 0 1 →
      decisionValue π P v - decisionValue π Q v ≤ d := by
  constructor
  · exact fun h π v hv ↦ (decisionValue_sub_le_deficiency π P Q v hv).trans h
  · intro h
    obtain ⟨_, _, π, v, hv, he⟩ := deficiency_attained P Q
    exact he.symm.trans_le (h π v hv)

/-- Closed-budget feasibility, also at zero. -/
theorem deficiency_le_iff_exists_decoder (P : Θ → FinDist Y) (Q : Θ → FinDist Z) (d : ℝ) :
    deficiency P Q ≤ d ↔ ∃ K : Z → FinDist Y, ∀ t, rowError P Q K t ≤ d := by
  constructor
  · intro h
    obtain ⟨K, hK, _⟩ := deficiency_attained P Q
    exact ⟨K, fun t ↦ (hK t).trans h⟩
  · rintro ⟨K, hK⟩
    apply (deficiency_le_iff_all_priors P Q d).mpr
    exact fun π v hv ↦ (decisionValue_sub_le_reconstructionError π P Q K v hv).trans
      (reconstructionError_le_of_rowError_le π P Q K hK)

/-- Exchange the order of the prior and the decoder. A different decoder
for each prior in the hypothesis yields one decoder for every state. -/
theorem exists_decoder_iff_forall_prior_exists (P : Θ → FinDist Y) (Q : Θ → FinDist Z)
    (d : ℝ) :
    (∃ K : Z → FinDist Y, ∀ t, rowError P Q K t ≤ d) ↔
      ∀ π : FinDist Θ, ∃ K : Z → FinDist Y, reconstructionError π P Q K ≤ d := by
  rw [← deficiency_le_iff_exists_decoder, deficiency_le_iff_all_priors]
  exact forall_congr' fun π ↦ (exists_reconstruction_iff π P Q d).symm

/-- Loss budgets add along chains of signal replacements. -/
theorem deficiency_triangle [Nonempty Z] (P : Θ → FinDist Y)
    (Q : Θ → FinDist Z) (R : Θ → FinDist W) :
    deficiency P R ≤ deficiency P Q + deficiency Q R := by
  apply (deficiency_le_iff_all_priors P R _).mpr
  intro π v hv
  rw [← sub_add_sub_cancel _ (decisionValue π Q v)]
  exact add_le_add (decisionValue_sub_le_deficiency π P Q v hv)
    (decisionValue_sub_le_deficiency π Q R v hv)

theorem deficiency_nonneg (P : Θ → FinDist Y) (Q : Θ → FinDist Z) :
    0 ≤ deficiency P Q := by
  obtain ⟨K, hK, _⟩ := deficiency_attained P Q
  exact le_trans (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_le_two)
    (hK (Classical.arbitrary Θ))

/-- At zero deficiency the single decoder recovers every row exactly. -/
theorem deficiency_eq_zero_iff (P : Θ → FinDist Y) (Q : Θ → FinDist Z) :
    deficiency P Q = 0 ↔ ∃ K : Z → FinDist Y, ∀ t, FinDist.finMixture (Q t) K = P t := by
  rw [show deficiency P Q = 0 ↔ deficiency P Q ≤ 0 from
    ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (deficiency_nonneg P Q)⟩,
    deficiency_le_iff_exists_decoder]
  apply exists_congr
  intro K
  apply forall_congr'
  intro t
  constructor
  · intro h
    unfold rowError at h
    have hn : (∑ y, |(P t).pmf y - (FinDist.finMixture (Q t) K).pmf y|) = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    apply FinDist.ext
    intro y
    have hy := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ abs_nonneg ((P t).pmf i - (FinDist.finMixture (Q t) K).pmf i))).mp hn
    exact (sub_eq_zero.mp (abs_eq_zero.mp (hy y (Finset.mem_univ y)))).symm
  · intro h
    simp [rowError, h]

omit [Fintype Θ] [Nonempty Θ] [Nonempty Y] in
private theorem row_payoff (P : Θ → FinDist Y) (Q : Θ → FinDist Z) (K : Z → FinDist Y)
    (t : Θ) (g : Y → ℝ) (l h : ℝ) (hg : ∀ y, g y ∈ Set.Icc l h) :
    |(P t).expect g - (FinDist.finMixture (Q t) K).expect g| ≤ rowError P Q K t * (h - l) := by
  let c := (h + l) / 2
  let f := fun y ↦ g y - c
  have shift (p : FinDist Y) : p.expect f = p.expect g - c := by
    unfold f
    rw [FinDist.expect_sub, FinDist.expect_const]
  rw [← sub_sub_sub_cancel_right ((P t).expect g) _ c, ← shift, ← shift]
  unfold rowError
  rw [div_mul_eq_mul_div, mul_div_assoc]
  simp only [FinDist.expect_eq_sum, smul_eq_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro y _
  rw [← sub_mul, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hy := hg y
  unfold f c
  exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩

omit [Fintype Θ] [Nonempty Θ] [Nonempty Y] in
/-- Transfer any randomized policy by decoding before acting. This absolute
error bound holds in each state, even when the original policy is suboptimal.
The decoder and policy need no knowledge of the prior. -/
theorem abs_transfer_payoff_le [Fintype A] (P : Θ → FinDist Y) (Q : Θ → FinDist Z)
    (K : Z → FinDist Y) (r : Y → FinDist A) (t : Θ) (u : A → ℝ)
    {l h : ℝ} (hu : ∀ a, u a ∈ Set.Icc l h) :
    |(P t).expect (fun y ↦ (r y).expect u) -
      (Q t).expect (fun z ↦ (FinDist.finMixture (K z) r).expect u)| ≤
        rowError P Q K t * (h - l) := by
  simp only [FinDist.expect_finMixture]
  rw [← FinDist.expect_finMixture (Q t) K]
  apply row_payoff
  intro y
  exact ⟨((r y).expect_const l).symm.trans_le
    ((r y).expect_mono _ u fun a ↦ (hu a).1),
    ((r y).expect_mono u _ fun a ↦ (hu a).2).trans_eq ((r y).expect_const h)⟩

/-- Fix the decoder once, before selecting a randomized policy, a state or
a bounded payoff. Each transferred rule is the composition of K with r. -/
theorem exists_uniform_policy_transfer (P : Θ → FinDist Y) (Q : Θ → FinDist Z) :
    ∃ K : Z → FinDist Y, ∀ {B : Type*} [Fintype B] (r : Y → FinDist B)
      (t : Θ) (u : B → ℝ) (l h : ℝ), l ≤ h → (∀ a, u a ∈ Set.Icc l h) →
        |(P t).expect (fun y ↦ (r y).expect u) -
          (Q t).expect (fun z ↦ (FinDist.finMixture (K z) r).expect u)| ≤
            deficiency P Q * (h - l) := by
  obtain ⟨K, hK, _⟩ := deficiency_attained P Q
  refine ⟨K, ?_⟩
  intro B _ r t u l h hl hu
  exact (abs_transfer_payoff_le P Q K r t u hu).trans
    (mul_le_mul_of_nonneg_right (hK t) (sub_nonneg.mpr hl))

/-- Economic units and arbitrary signed payoffs. Action-independent transfers
are unrestricted and the spread bound may be zero. -/
theorem decisionValue_sub_le_deficiency_mul [Fintype A] [Nonempty A]
    (π : FinDist Θ) (P : Θ → FinDist Y) (Q : Θ → FinDist Z) (u : A → Θ → ℝ)
    {D : ℝ} (hu : ∀ a b t, u b t - u a t ≤ D) :
    decisionValue π P u - decisionValue π Q u ≤ deficiency P Q * D := by
  obtain ⟨K, hK, _⟩ := deficiency_attained P Q
  obtain ⟨r, hr⟩ := exists_rulePayoff_eq_decisionValue π P u
  let R := fun t ↦ FinDist.finMixture (Q t) K
  have hq := (rulePayoff_le_decisionValue π R u r).trans (decisionValue_garble_le π Q u K)
  rw [← hr]
  refine (sub_le_sub le_rfl hq).trans ?_
  rw [rulePayoff, rulePayoff, ← FinDist.expect_sub]
  refine le_trans (π.expect_mono _ (fun _ ↦ deficiency P Q * D) ?_) (π.expect_const _).le
  intro t
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ (fun b ↦ u b t) Finset.univ_nonempty
  have hd : 0 ≤ D := by simpa using hu a a t
  have h := row_payoff P Q K t (fun y ↦ u (r y) t) (u a t) (D + u a t)
    (fun y ↦ ⟨ha _ (Finset.mem_univ _), sub_le_iff_le_add.mp (hu a (r y) t)⟩)
  rw [add_sub_cancel_right] at h
  exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_right (hK t) hd))

omit [Nonempty Θ] [Nonempty Y] in
private theorem pure_error [DecidableEq Θ] (p : FinDist Θ) (t : Θ) :
    rowError (fun s ↦ FinDist.pure s) (fun _ ↦ FinDist.pure ()) (fun _ ↦ p) t =
      1 - p.pmf t := by
  unfold rowError
  rw [FinDist.finMixture_pure_left, ← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
  have h : ∑ i ∈ Finset.univ.erase t, |(FinDist.pure t).pmf i - p.pmf i| =
      ∑ i ∈ Finset.univ.erase t, p.pmf i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [FinDist.pure_pmf_of_ne (Finset.mem_erase.mp hi).1.symm, zero_sub, abs_neg,
      abs_of_nonneg (p.nonneg i)]
  rw [h, FinDist.pure_pmf_self, abs_of_nonneg (sub_nonneg.mpr (p.pmf_le_one t))]
  have hs := p.sum_one
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)] at hs
  linarith

/-- Replacing perfect information by silence costs exactly one minus
the reciprocal state count. The optimal decoder draws uniformly. -/
theorem deficiency_perfect_noInfo [DecidableEq Θ] :
    deficiency (fun t : Θ ↦ FinDist.pure t) (fun _ ↦ FinDist.pure ()) =
      1 - (Fintype.card Θ : ℝ)⁻¹ := by
  apply le_antisymm
  · apply (deficiency_le_iff_exists_decoder _ _ _).mpr
    refine ⟨fun _ ↦ FinDist.uniform, ?_⟩
    intro t
    rw [pure_error, FinDist.uniform_pmf]
  · obtain ⟨K, hK, _⟩ := deficiency_attained (fun t : Θ ↦ FinDist.pure t)
      (fun _ ↦ FinDist.pure ())
    let p := K ()
    obtain ⟨t, _, ht⟩ := Finset.exists_min_image Finset.univ p.pmf Finset.univ_nonempty
    have hp : p.pmf t ≤ (Fintype.card Θ : ℝ)⁻¹ := by
      have hs := Finset.sum_le_sum ht
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, p.sum_one] at hs
      rw [← one_div, le_div_iff₀ (by exact_mod_cast Fintype.card_pos), mul_comm]
      exact hs
    refine le_trans ?_ (hK t)
    change 1 - _ ≤ rowError _ _ (fun _ : Unit ↦ p) t
    rw [pure_error]
    exact sub_le_sub le_rfl hp

end MathEconLib.Decision
