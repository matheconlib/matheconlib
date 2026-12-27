/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Energy.StochasticELCC
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Capacity credit under an upper-tail energy constraint

The parameter τ is tail probability, so τ = 0.05 denotes the worst 5% of paths.
Use the finite risk envelope: select mass τ from the original law and normalize.
Fractions of atoms are allowed. Maximize separately for the baseline and the battery.
The worst paths can change when capacity is retired.

Dispatch observes current net demand. Weather and other generator outages may be
correlated across the trace. The retired block supplies one MW per MW in every hour.
The criterion concerns total unmet MWh per path, with no terminal reserve constraint.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.FirmCapacity

open MathEconLib.Probability

variable {Ω : Type*} [Fintype Ω] (P : FinDist Ω) (τ : Set.Ioc (0 : ℝ) 1)

/-- Normalized selections of probability mass τ, including fractional atoms. -/
def tailLaws : Set (FinDist Ω) :=
  {Q | ∀ ω, τ.val * Q.pmf ω ≤ P.pmf ω}

/-- Upper conditional value at risk of a finite loss in the risk-envelope convention. -/
def cvar (L : Ω → ℝ) : ℝ :=
  sSup ((fun Q : FinDist Ω ↦ Q.expect L) '' tailLaws P τ)

theorem mem_tailLaws : P ∈ tailLaws P τ :=
  fun ω ↦ mul_le_of_le_one_left (P.nonneg ω) τ.property.2

/-- A maximizing tail law always exists, including when losses tie. -/
theorem cvar_attained (L : Ω → ℝ) :
    ∃ Q ∈ tailLaws P τ, cvar P τ L = Q.expect L ∧
      ∀ R ∈ tailLaws P τ, R.expect L ≤ Q.expect L := by
  have hc : IsClosed (tailLaws P τ) := by
    unfold tailLaws
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro ω
    exact isClosed_le (continuous_const.mul
      ((continuous_apply ω).comp continuous_subtype_val)) continuous_const
  have he : Continuous (fun Q : FinDist Ω ↦ Q.expect L) := by
    simp only [FinDist.expect, smul_eq_mul]
    exact continuous_finsetSum _ fun ω _ ↦
      ((continuous_apply ω).comp continuous_subtype_val).mul continuous_const
  obtain ⟨Q, hQ, hm⟩ := hc.isCompact.exists_isMaxOn ⟨P, mem_tailLaws P τ⟩ he.continuousOn
  refine ⟨Q, hQ, ?_, fun _ h ↦ hm h⟩
  apply IsGreatest.csSup_eq
  refine ⟨⟨Q, hQ, rfl⟩, ?_⟩
  rintro _ ⟨R, hR, rfl⟩
  exact hm hR

theorem cvar_le_iff (L : Ω → ℝ) (b : ℝ) :
    cvar P τ L ≤ b ↔ ∀ Q ∈ tailLaws P τ, Q.expect L ≤ b := by
  obtain ⟨Q, hQ, he, hm⟩ := cvar_attained P τ L
  rw [he]
  exact ⟨fun h R hR ↦ (hm R hR).trans h, fun h ↦ h Q hQ⟩

theorem cvar_mono {L M : Ω → ℝ} (h : ∀ ω, L ω ≤ M ω) :
    cvar P τ L ≤ cvar P τ M := by
  rw [cvar_le_iff]
  intro Q hQ
  exact (Q.expect_mono L M h).trans ((cvar_le_iff P τ M _).mp le_rfl Q hQ)

/-- Taking the entire distribution recovers the mean criterion. -/
theorem cvar_full (L : Ω → ℝ) :
    cvar P ⟨1, zero_lt_one, le_rfl⟩ L = P.expect L := by
  obtain ⟨Q, hQ, he, _⟩ := cvar_attained P ⟨1, zero_lt_one, le_rfl⟩ L
  have h : Q = P := by
    apply FinDist.ext
    intro ω
    have hl (i : Ω) : Q.pmf i ≤ P.pmf i := by simpa using hQ i
    exact (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun i _ ↦ hl i)).mp
      (Q.sum_one.trans P.sum_one.symm) ω (Finset.mem_univ _)
  rwa [h] at he

namespace Battery

variable {n : ℕ} {B : Battery} {s : ℝ} (d : Ω → Fin n → ℝ)

/-- Tail risk under the causal dispatch rule for k remaining firm MW. -/
def tailRisk (B : Battery) (s k : ℝ) : ℝ :=
  cvar P τ (fun ω ↦ loss (d ω) (B.schedule s (d ω) k) k)

/-- A single causal dispatch is optimal for every tail mass and law. -/
theorem tail_causal_iff (hs : s ∈ Set.Icc 0 B.energy) (k b : ℝ) :
    (∃ g, Causal d g ∧ (∀ ω, B.Valid s (g ω)) ∧
      cvar P τ (fun ω ↦ loss (d ω) (g ω) k) ≤ b) ↔ tailRisk P τ d B s k ≤ b := by
  constructor
  · rintro ⟨g, _, hg, h⟩
    exact (cvar_mono P τ (fun ω ↦ optimal hs (hg ω) (d ω) k)).trans h
  · exact fun h ↦ ⟨_, schedule_causal B s k d, fun ω ↦ B.schedule_valid hs (d ω) k, h⟩

/-- Mean and tail budgets can be tested separately even though they must be met
by the same causal policy. This allows a planner to impose both safeguards. -/
theorem joint_budget_iff (hs : s ∈ Set.Icc 0 B.energy) (k meanCap tailCap : ℝ) :
    (∃ g, Causal d g ∧ (∀ ω, B.Valid s (g ω)) ∧
      P.expect (fun ω ↦ loss (d ω) (g ω) k) ≤ meanCap ∧
      cvar P τ (fun ω ↦ loss (d ω) (g ω) k) ≤ tailCap) ↔
      risk P d B s k ≤ meanCap ∧ tailRisk P τ d B s k ≤ tailCap := by
  constructor
  · rintro ⟨g, hc, hg, hm, ht⟩
    exact ⟨(risk_le P d hs hg k).trans hm, (tail_causal_iff P τ d hs k tailCap).mp
      ⟨g, hc, hg, ht⟩⟩
  · rintro ⟨hm, ht⟩
    exact ⟨_, schedule_causal B s k d, fun ω ↦ B.schedule_valid hs (d ω) k, hm, ht⟩

/-- Baseline CVaR with the original fleet and no storage. -/
def tailBaseline (K : ℝ) : ℝ :=
  cvar P τ (fun ω ↦ unserved (fun _ ↦ 1) (d ω) K)

/-- Sharp physical retirement interval. The endpoint is feasible. Above it, one
admissible tail law rules out every dispatch, including anticipative schedules. -/
theorem exists_tail_retirement (hs : s ∈ Set.Icc 0 B.energy) {K : ℝ} (hK : 0 ≤ K) :
    ∃ r ∈ Set.Icc 0 K,
      (∀ x : ℝ, (x ∈ Set.Icc 0 K ∧ ∃ g, Causal d g ∧ (∀ ω, B.Valid s (g ω)) ∧
        cvar P τ (fun ω ↦ loss (d ω) (g ω) (K - x)) ≤ tailBaseline P τ d K) ↔
          x ∈ Set.Icc 0 r) ∧
      ∀ x ∈ Set.Icc 0 K, r < x → ∃ Q ∈ tailLaws P τ, ∀ g : Ω → Fin n → ℝ,
        (∀ ω, B.Valid s (g ω)) →
          tailBaseline P τ d K < Q.expect (fun ω ↦ loss (d ω) (g ω) (K - x)) := by
  let b := tailBaseline P τ d K
  let S := {x : ℝ | ∀ Q ∈ tailLaws P τ, risk Q d B s (K - x) ≤ b}
  have closed : IsClosed S := by
    unfold S
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun Q ↦ ?_
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun _ ↦ ?_
    exact isClosed_le ((continuous_risk Q d B s).comp
      (continuous_const.sub continuous_id)) continuous_const
  have hzero : 0 ∈ S := by
    intro Q hQ
    rw [sub_zero]
    have h : baseline Q d K ≤ b :=
      (cvar_le_iff P τ (fun ω ↦ unserved (fun _ ↦ 1) (d ω) K) b).mp le_rfl Q hQ
    refine le_trans ?_ h
    simpa [baseline, loss] using risk_le Q d hs (fun _ ↦ valid_idle hs) K
  obtain ⟨r, ⟨hr, hS⟩, hmax⟩ := (isCompact_Icc.inter_right closed).exists_isMaxOn
    (s := Set.Icc 0 K ∩ S) ⟨0, ⟨le_rfl, hK⟩, hzero⟩ continuous_id.continuousOn
  refine ⟨r, hr, ?_, ?_⟩
  · intro x
    rw [tail_causal_iff P τ d hs, tailRisk, cvar_le_iff]
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx.1, hmax (show x ∈ Set.Icc 0 K ∩ S from ⟨hx, h⟩)⟩
    · rintro ⟨hx, hxr⟩
      exact ⟨⟨hx, hxr.trans hr.2⟩, fun Q hQ ↦
        (risk_antitone Q d hs (sub_le_sub_left hxr K)).trans (hS Q hQ)⟩
  · intro x hx hxr
    have hbad : ¬ ∀ Q ∈ tailLaws P τ, risk Q d B s (K - x) ≤ b :=
      fun h ↦ hxr.not_ge (hmax (show x ∈ Set.Icc 0 K ∩ S from ⟨hx, h⟩))
    push Not at hbad
    obtain ⟨Q, hQ, h⟩ := hbad
    exact ⟨Q, hQ, fun g hg ↦ h.trans_le (risk_le Q d hs hg _)⟩

end Battery

/-- On two paths the worse path gets its largest admissible probability. -/
theorem cvar_binary (p : unitInterval) (L : Bool → ℝ) (h : L false ≤ L true) :
    let q : unitInterval := ⟨min 1 (p.val / τ.val),
      le_min zero_le_one (div_nonneg p.property.1 τ.property.1.le), min_le_left _ _⟩
    cvar (FinDist.mixture p (FinDist.pure true) (FinDist.pure false)) τ L =
      (FinDist.mixture q (FinDist.pure true) (FinDist.pure false)).expect L := by
  intro q
  let D := fun t : unitInterval ↦ FinDist.mixture t (FinDist.pure true) (FinDist.pure false)
  have ht (t : unitInterval) : (D t).pmf true = t.val := by
    simp only [D, FinDist.mixture_pmf, FinDist.pure_pmf]
    simp
  have hf (t : unitInterval) : (D t).pmf false = 1 - t.val := by
    simp only [D, FinDist.mixture_pmf, FinDist.pure_pmf]
    simp
  have hq : p.val ≤ q.val := le_min p.property.2
    ((le_div_iff₀ τ.property.1).mpr (mul_le_of_le_one_right p.property.1 τ.property.2))
  have hmem : D q ∈ tailLaws (D p) τ := by
    intro i
    cases i
    · rw [hf, hf]
      exact (mul_le_of_le_one_left (sub_nonneg.mpr q.property.2) τ.property.2).trans
        (sub_le_sub_left hq _)
    · rw [ht, ht, mul_comm]
      exact (le_div_iff₀ τ.property.1).mp (min_le_right _ _)
  apply le_antisymm
  · rw [cvar_le_iff]
    intro Q hQ
    have hu : Q.pmf true ≤ q.val := le_min (Q.pmf_le_one _)
      ((le_div_iff₀ τ.property.1).mpr (by rw [mul_comm, ← ht p]; exact hQ true))
    have he := Q.sum_one
    have univ : (Finset.univ : Finset Bool) = {true, false} := by decide
    rw [univ, Finset.sum_insert (by decide : true ∉ ({false} : Finset Bool)),
      Finset.sum_singleton] at he
    change Q.expect L ≤ (D q).expect L
    simp only [FinDist.expect, univ, Finset.sum_insert (by decide : true ∉ ({false} : Finset Bool)),
      Finset.sum_singleton, smul_eq_mul, ht, hf]
    linarith only [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr h),
      congrArg (fun a ↦ a * L false) he]
  · exact (cvar_le_iff (D p) τ L _).mp le_rfl (D q) hmem

namespace Battery

/-- A full 2 MWh battery faces 7 MW load against 5 firm MW. With probability p
the second hour also needs 7 MW, otherwise just 2 MW. Once p reaches the tail
mass the firm credit is exactly one MW, even if the mean test allows more. -/
theorem two_hour_tail_credit (p : unitInterval) (x : ℝ) :
    let A : Battery := ⟨2, 2, 2, 1, by norm_num, by norm_num, by norm_num,
      by norm_num [Set.mem_Ioc]⟩
    let v : Bool → Fin 2 → ℝ := fun w ↦ ![7, if w then 7 else 2]
    let Q := FinDist.mixture p (FinDist.pure true) (FinDist.pure false)
    tailRisk Q τ v A 2 (5 - x) ≤ tailBaseline Q τ v 5 ↔
      x ≤ 2 / (1 + min 1 (p.val / τ.val)) := by
  intro A v Q
  let q : unitInterval := ⟨min 1 (p.val / τ.val),
    le_min zero_le_one (div_nonneg p.property.1 τ.property.1.le), min_le_left _ _⟩
  have hs : (2 : ℝ) ∈ Set.Icc 0 A.energy := by norm_num [Set.mem_Icc, A]
  have hv (i : Fin 2) : v false i ≤ v true i := by
    cases i using Fin.cases with
    | zero => norm_num [v]
    | succ i =>
      have hi : i = 0 := Subsingleton.elim _ _
      rw [hi]
      norm_num [v]
  have hb : unserved (fun _ ↦ 1) (v false) 5 ≤ unserved (fun _ ↦ 1) (v true) 5 := by
    unfold unserved
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (max_le_max (sub_le_sub (hv i) le_rfl) le_rfl) zero_le_one
  let g := fun w ↦ A.schedule 2 (v w) (5 - x)
  have hg : loss (v false) (g false) (5 - x) ≤ loss (v true) (g true) (5 - x) := by
    refine (optimal hs (A.schedule_valid hs (v true) (5 - x)) (v false) (5 - x)).trans ?_
    unfold loss unserved g
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (max_le_max (sub_le_sub (sub_le_sub (hv i) le_rfl) le_rfl) le_rfl) zero_le_one
  unfold tailRisk tailBaseline Q
  rw [cvar_binary τ p _ hg, cvar_binary τ p _ hb]
  exact two_hour_credit q x

end Battery

end MathEconLibExamples.FirmCapacity
