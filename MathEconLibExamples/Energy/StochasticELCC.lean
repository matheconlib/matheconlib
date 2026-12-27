/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Energy.StorageELCC
public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Storage capacity credit before weather and outages are observed

A finite law covers entire chronological paths. Net demand includes weather-dependent
renewable output and losses of other generation. Retiring one firm MW reduces available
power by one MW in every hour and path. The battery starts at a common stock and sees
current net demand before acting. Future demand and scenario labels are unavailable.

One causal policy minimizes expected unserved energy even against perfect foresight.
The largest common load increase is attained. Greedy dispatch serves every smaller
increase at or below the baseline expectation. Some individual paths may fare worse.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.FirmCapacity.Battery

open MathEconLib.Probability

variable {Ω : Type*} {n : ℕ} {B : Battery} {s : ℝ}

/-- Paths indistinguishable up to and including the current hour get the same action. -/
def Causal (d g : Ω → Fin n → ℝ) : Prop :=
  ∀ ω ν i, (∀ j, j ≤ i → d ω j = d ν j) → g ω i = g ν i

private theorem same_action (B : Battery) (s k : ℝ) (d e : Fin n → ℝ) (i : Fin n)
    (h : ∀ j, j ≤ i → d j = e j) : B.schedule s d k i = B.schedule s e k i := by
  induction n generalizing s with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have h0 := h 0 (Fin.zero_le _)
    cases i using Fin.cases with
    | zero => simp only [schedule, Fin.cons_zero, h0]
    | succ i =>
      simp only [schedule, Fin.cons_succ, h0]
      exact ih _ _ _ _ fun j hj ↦ h j.succ (Nat.succ_le_succ hj)

/-- Implementation needs neither scenario labels nor forecasts. -/
theorem schedule_causal (B : Battery) (s k : ℝ) (d : Ω → Fin n → ℝ) :
    Causal d (fun ω ↦ B.schedule s (d ω) k) :=
  fun ω ν i h ↦ same_action B s k (d ω) (d ν) i h

variable [Fintype Ω] (P : FinDist Ω) (d : Ω → Fin n → ℝ)

/-- Expected unserved MWh under the causal dispatch rule at remaining firm MW k. -/
def risk (B : Battery) (s k : ℝ) : ℝ :=
  P.expect fun ω ↦ loss (d ω) (B.schedule s (d ω) k) k

/-- Perfect foresight cannot lower expected unmet MWh under this objective. -/
theorem risk_le (hs : s ∈ Set.Icc 0 B.energy) {g : Ω → Fin n → ℝ}
    (hg : ∀ ω, B.Valid s (g ω)) (k : ℝ) :
    risk P d B s k ≤ P.expect (fun ω ↦ loss (d ω) (g ω) k) :=
  P.expect_mono _ _ fun ω ↦ optimal hs (hg ω) (d ω) k

/-- A single scalar test decides feasibility with a causal policy. -/
theorem causal_iff (hs : s ∈ Set.Icc 0 B.energy) (k b : ℝ) :
    (∃ g, Causal d g ∧ (∀ ω, B.Valid s (g ω)) ∧
      P.expect (fun ω ↦ loss (d ω) (g ω) k) ≤ b) ↔ risk P d B s k ≤ b := by
  constructor
  · rintro ⟨g, _, hg, h⟩
    exact (risk_le P d hs hg k).trans h
  · exact fun h ↦ ⟨_, schedule_causal B s k d, fun ω ↦ B.schedule_valid hs (d ω) k, h⟩

private theorem continuous_action (B : Battery) (v : Fin n → ℝ) (i : Fin n)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun k ↦ B.schedule (f k) v k i) := by
  induction n generalizing f with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have hv : Continuous (fun k ↦ B.dispatch (f k) (v 0 - k)) := by
      unfold dispatch
      fun_prop
    cases i using Fin.cases with
    | zero => simpa only [schedule, Fin.cons_zero] using hv
    | succ i =>
      simp only [schedule, Fin.cons_succ]
      apply ih
      exact hf.sub (hv.max (continuous_const.mul hv))

theorem continuous_risk (B : Battery) (s : ℝ) : Continuous (risk P d B s) := by
  unfold risk FinDist.expect loss unserved
  apply continuous_finsetSum
  intro ω _
  simp only [smul_eq_mul]
  apply Continuous.mul continuous_const
  apply continuous_finsetSum
  intro i _
  have hv := continuous_action B (d ω) i (continuous_const (y := s))
  exact continuous_const.mul (((continuous_const.sub hv).sub continuous_id).max continuous_const)

theorem risk_antitone (hs : s ∈ Set.Icc 0 B.energy) : Antitone (risk P d B s) := by
  intro k l h
  refine (risk_le P d hs (fun ω ↦ B.schedule_valid hs (d ω) k) l).trans ?_
  unfold risk
  apply P.expect_mono
  intro ω
  unfold loss unserved
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (max_le_max (sub_le_sub_left h _) le_rfl) zero_le_one

/-- Expected unmet MWh with no battery and K firm MW. -/
def baseline (K : ℝ) : ℝ :=
  P.expect (fun ω ↦ unserved (fun _ ↦ 1) (d ω) K)

private theorem first_bound (hs : s ∈ Set.Icc 0 B.energy)
    (v : Fin (n + 1) → ℝ) (K x : ℝ) :
    x ≤ loss v (B.schedule s v (K - x)) (K - x) + (B.discharge + K - v 0) := by
  let g := B.schedule s v (K - x)
  have hg : B.Valid s g := B.schedule_valid hs _ _
  rw [Valid] at hg
  change x ≤ loss v g (K - x) + _
  unfold loss unserved
  rw [Fin.sum_univ_succ, one_mul]
  have hn : 0 ≤ ∑ i : Fin n, (1 : ℝ) * max (v i.succ - g i.succ - (K - x)) 0 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg zero_le_one (le_max_right _ _)
  linarith only [hn, hg.1.1.2, le_max_left (v 0 - g 0 - (K - x)) (0 : ℝ)]

/-- One common load increment chosen before the path is known. The entire feasible
set is a closed lower interval. A zero baseline includes existing headroom. -/
theorem exists_stochastic_elcc (hs : s ∈ Set.Icc 0 B.energy)
    (v : Ω → Fin (n + 1) → ℝ) (K : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x : ℝ, risk P v B s (K - x) ≤ baseline P v K ↔ x ≤ c := by
  let L := fun x ↦ risk P v B s (K - x)
  let m := fun ω ↦ B.discharge + K - v ω 0
  let M := baseline P v K + P.expect m
  have bound (x : ℝ) (h : L x ≤ baseline P v K) : x ≤ M := by
    let a := fun ω ↦ loss (v ω) (B.schedule s (v ω) (K - x)) (K - x)
    have he := P.expect_mono (fun _ ↦ x) (fun ω ↦ a ω + m ω)
      (fun ω ↦ first_bound hs (v ω) K x)
    change P.expect (fun _ ↦ x) ≤ P.expect (a + m) at he
    rw [P.expect_const, P.expect_add] at he
    exact he.trans (add_le_add_left h _)
  have h0 : L 0 ≤ baseline P v K := by
    simpa [L, baseline, loss] using risk_le P v hs (fun _ ↦ valid_idle hs) K
  have hl : Continuous L :=
    (continuous_risk P v B s).comp (continuous_const.sub continuous_id)
  have hc : IsCompact (Set.Icc 0 M ∩ {x | L x ≤ baseline P v K}) :=
    isCompact_Icc.inter_right (isClosed_le hl continuous_const)
  obtain ⟨c, ⟨⟨hc0, _⟩, hgood⟩, hmax⟩ := hc.exists_isMaxOn
    ⟨0, ⟨le_rfl, bound 0 h0⟩, h0⟩ continuous_id.continuousOn
  refine ⟨c, hc0, fun x ↦ ⟨fun h ↦ ?_, fun hx ↦ ?_⟩⟩
  · rcases le_total x 0 with hx | hx
    · exact hx.trans hc0
    exact hmax (show x ∈ Set.Icc 0 M ∩ {x | L x ≤ baseline P v K} from ⟨⟨hx, bound x h⟩, h⟩)
  · exact (risk_antitone P v hs (sub_le_sub_left hx K)).trans hgood

/-- The same physical retirement is made in every scenario. A causal dispatch
achieves the limiting retirement and perfect information cannot enlarge it. -/
theorem exists_common_retirement (hs : s ∈ Set.Icc 0 B.energy)
    (v : Ω → Fin (n + 1) → ℝ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ r ∈ Set.Icc 0 K, ∀ x : ℝ,
      (x ∈ Set.Icc 0 K ∧ ∃ g, Causal v g ∧ (∀ ω, B.Valid s (g ω)) ∧
        P.expect (fun ω ↦ loss (v ω) (g ω) (K - x)) ≤ baseline P v K) ↔ x ∈ Set.Icc 0 r := by
  obtain ⟨c, hc, h⟩ := exists_stochastic_elcc P hs v K
  refine ⟨min K c, ⟨le_min hK hc, min_le_left _ _⟩, fun x ↦ ?_⟩
  rw [causal_iff P v hs, h x, Set.mem_Icc, Set.mem_Icc, le_min_iff, and_assoc]

/-- A full 2 MWh store against 5 firm MW with first-hour demand 7. The shortage
persists with probability p. Credit is 2/(1+p), so at equal odds it is 4/3 MW
even though averaging the separate credits of 1 and 2 MW gives 3/2 MW. -/
theorem two_hour_credit (p : unitInterval) (x : ℝ) :
    let A : Battery := ⟨2, 2, 2, 1, by norm_num, by norm_num, by norm_num,
      by norm_num [Set.mem_Ioc]⟩
    let v : Bool → Fin 2 → ℝ := fun w ↦ ![7, if w then 7 else 2]
    let Q := FinDist.mixture p (FinDist.pure true) (FinDist.pure false)
    risk Q v A 2 (5 - x) ≤ baseline Q v 5 ↔ x ≤ 2 / (1 + (p : ℝ)) := by
  intro A v Q
  have hs : (2 : ℝ) ∈ Set.Icc 0 A.energy := by norm_num [Set.mem_Icc, A]
  have hp := p.property.1
  have hq := p.property.2
  have hd : 0 < 1 + (p : ℝ) := by linarith
  have base : baseline Q v 5 = p.val * 4 + (1 - p.val) * 2 := by
    norm_num [baseline, Q, FinDist.expect_mixture, FinDist.expect_pure, unserved,
      Fin.sum_univ_two, v, smul_eq_mul, max_def]
  have formula (y : ℝ) (hy : 0 ≤ y) :
      risk Q v A 2 (5 - y) =
        p.val * (y + (7 - (5 - y))) +
        (1 - p.val) * (y + max (2 - max (-2) (min (2 - (5 - y)) 0) - (5 - y)) 0) := by
    have hm : min (7 - (5 - y)) 2 = 2 := min_eq_right (by linarith)
    have hz : 0 ≤ 7 - (5 - y) := by linarith
    norm_num [risk, Q, FinDist.expect_mixture, FinDist.expect_pure, loss, unserved,
      Fin.sum_univ_two, v, smul_eq_mul, A, schedule, dispatch, after, hm,
      max_eq_left hy, min_eq_right hz, max_eq_left hz]
  rw [base]
  constructor
  · intro h
    rcases le_total x 0 with hx | hx
    · exact hx.trans (div_nonneg (by norm_num) hd.le)
    rw [formula x hx] at h
    apply (le_div_iff₀ hd).mpr
    have hw := mul_nonneg (sub_nonneg.mpr hq)
      (le_max_right (2 - max (-2) (min (2 - (5 - x)) 0) - (5 - x)) 0)
    linarith only [h, hw]
  · intro h
    let y := 2 / (1 + (p : ℝ))
    have hy : 0 ≤ y := div_nonneg (by norm_num) hd.le
    have hy2 : y ≤ 2 := (div_le_iff₀ hd).mpr (by linarith)
    have hm : 2 - max (-2) (min (2 - (5 - y)) 0) - (5 - y) ≤ 0 := by
      have hl := le_max_right (-2 : ℝ) (min (2 - (5 - y)) 0)
      rw [min_eq_left (by linarith : 2 - (5 - y) ≤ 0)] at hl ⊢
      linarith
    refine (risk_antitone Q v hs (sub_le_sub_left h 5)).trans ?_
    rw [formula y hy, max_eq_right hm]
    have he : y * (1 + p.val) = 2 := div_mul_cancel₀ _ hd.ne'
    linarith only [he]

end MathEconLibExamples.FirmCapacity.Battery
