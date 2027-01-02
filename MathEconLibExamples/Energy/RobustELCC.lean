/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Energy.TailELCC
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Firm retirement under uncertain path probabilities

Choose one retirement before the weather and outage law is known. One causal battery
policy must preserve upper-tail reliability under each plausible law relative to
the original fleet under that same law. The tail mass τ may be one for mean loss.

The robust limit is the infimum of individual limits. It is feasible even for an
open family of laws with no least favorable member. Any larger physical proposal
admits a particular law and tail selection defeating even perfect foresight.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.FirmCapacity.Battery

open MathEconLib.Probability

variable {Ω : Type*} [Fintype Ω] {n : ℕ} {B : Battery} {s K : ℝ}
    (U : Set (FinDist Ω)) (τ : Set.Ioc (0 : ℝ) 1) (d : Ω → Fin n → ℝ)

/-- One physical retirement and one policy, with a separate baseline for each law. -/
def Robust (B : Battery) (s K x : ℝ) : Prop :=
  x ∈ Set.Icc 0 K ∧ ∃ g, Causal d g ∧ (∀ ω, B.Valid s (g ω)) ∧
    ∀ P ∈ U, cvar P τ (fun ω ↦ loss (d ω) (g ω) (K - x)) ≤ tailBaseline P τ d K

/-- The dispatch rule depends only on the observed net loads and remaining fleet.
It simultaneously passes every test that any policy could pass individually. -/
theorem robust_iff (hs : s ∈ Set.Icc 0 B.energy) (K x : ℝ) :
    Robust U τ d B s K x ↔ x ∈ Set.Icc 0 K ∧
      ∀ P ∈ U, tailRisk P τ d B s (K - x) ≤ tailBaseline P τ d K := by
  constructor
  · rintro ⟨hx, g, hc, hg, h⟩
    exact ⟨hx, fun P hP ↦ (tail_causal_iff P τ d hs _ _).mp ⟨g, hc, hg, h P hP⟩⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, _, schedule_causal B s (K - x) d, fun ω ↦ B.schedule_valid hs _ _, h⟩

/-- Physical capacity credit for a specified path distribution. -/
def lawLimit (B : Battery) (s K : ℝ) (P : FinDist Ω) : ℝ :=
  sSup {x | x ∈ Set.Icc 0 K ∧ tailRisk P τ d B s (K - x) ≤ tailBaseline P τ d K}

theorem lawLimit_spec (hs : s ∈ Set.Icc 0 B.energy) (hK : 0 ≤ K) (P : FinDist Ω) :
    lawLimit τ d B s K P ∈ Set.Icc 0 K ∧
    ∀ x : ℝ, (x ∈ Set.Icc 0 K ∧ tailRisk P τ d B s (K - x) ≤ tailBaseline P τ d K) ↔
      x ∈ Set.Icc 0 (lawLimit τ d B s K P) := by
  obtain ⟨r, hr, h, _⟩ := exists_tail_retirement P τ d hs hK
  simp_rw [tail_causal_iff P τ d hs] at h
  have he : lawLimit τ d B s K P = r := by
    apply IsGreatest.csSup_eq
    exact ⟨(h r).mpr ⟨hr.1, le_rfl⟩, fun x hx ↦ ((h x).mp hx).2⟩
  rw [he]
  exact ⟨hr, h⟩

/-- Infimum across the specified nonempty ambiguity set. -/
def robustLimit (B : Battery) (s K : ℝ) : ℝ :=
  sInf (lawLimit τ d B s K '' U)

/-- The robust endpoint is attained. No compactness of the ambiguity set is needed. -/
theorem robust_limit_iff (hU : U.Nonempty) (hs : s ∈ Set.Icc 0 B.energy) (hK : 0 ≤ K)
    (x : ℝ) : Robust U τ d B s K x ↔ x ∈ Set.Icc 0 (robustLimit U τ d B s K) := by
  have hb : BddBelow (lawLimit τ d B s K '' U) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨P, _, rfl⟩
    exact (lawLimit_spec τ d hs hK P).1.1
  rw [robust_iff U τ d hs, Set.mem_Icc, Set.mem_Icc, robustLimit,
    le_csInf_iff hb (hU.image _)]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx.1, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    exact (((lawLimit_spec τ d hs hK P).2 x).mp ⟨hx, h P hP⟩).2
  · rintro ⟨hx, h⟩
    have ok (P) (hP : P ∈ U) := ((lawLimit_spec τ d hs hK P).2 x).mpr
      ⟨hx, h _ ⟨P, hP, rfl⟩⟩
    obtain ⟨P, hP⟩ := hU
    exact ⟨(ok P hP).1, fun Q hQ ↦ (ok Q hQ).2⟩

theorem robust_attained (hU : U.Nonempty) (hs : s ∈ Set.Icc 0 B.energy) (hK : 0 ≤ K) :
    Robust U τ d B s K (robustLimit U τ d B s K) := by
  have hz : Robust U τ d B s K 0 := by
    rw [robust_iff U τ d hs]
    refine ⟨⟨le_rfl, hK⟩, fun P _ ↦ ?_⟩
    obtain ⟨hl, he⟩ := lawLimit_spec τ d hs hK P
    exact ((he 0).mpr ⟨le_rfl, hl.1⟩).2
  exact (robust_limit_iff U τ d hU hs hK _).mpr
    ⟨((robust_limit_iff U τ d hU hs hK 0).mp hz).2, le_rfl⟩

/-- Each excessive physical proposal has a refutation independent of dispatch. -/
theorem adverse_law (hU : U.Nonempty) (hs : s ∈ Set.Icc 0 B.energy)
    {x : ℝ} (hx : x ∈ Set.Icc 0 K) (h : robustLimit U τ d B s K < x) :
    ∃ P ∈ U, ∃ Q ∈ tailLaws P τ, ∀ g : Ω → Fin n → ℝ, (∀ ω, B.Valid s (g ω)) →
      tailBaseline P τ d K < Q.expect (fun ω ↦ loss (d ω) (g ω) (K - x)) := by
  have hK := hx.1.trans hx.2
  have hn := mt (robust_limit_iff U τ d hU hs hK x).mp (fun he ↦ h.not_ge he.2)
  rw [robust_iff U τ d hs, and_iff_right hx] at hn
  push Not at hn
  obtain ⟨P, hP, hp⟩ := hn
  obtain ⟨r, _, hr, bad⟩ := exists_tail_retirement P τ d hs hK
  refine ⟨P, hP, bad x hx (lt_of_not_ge fun hxr ↦ hp.not_ge ?_)⟩
  exact (tail_causal_iff P τ d hs _ _).mp ((hr x).mpr ⟨hx.1, hxr⟩).2

/-- Signed change in unmet MWh on each path under the common dispatch. -/
def excess (B : Battery) (s K x : ℝ) (ω : Ω) : ℝ :=
  loss (d ω) (B.schedule s (d ω) (K - x)) (K - x) - unserved (fun _ ↦ 1) (d ω) K

/-- Replace a fraction ε of the nominal law by any distribution over the path space. -/
def contamination (P : FinDist Ω) (ε : unitInterval) : Set (FinDist Ω) :=
  Set.range fun R : FinDist Ω ↦ FinDist.mixture ε R P

/-- Under the mean criterion it suffices to put all contamination on one path
at a time. Paths absent from the nominal support are included. -/
theorem contamination_iff (hs : s ∈ Set.Icc 0 B.energy) (P : FinDist Ω)
    (ε : unitInterval) (K x : ℝ) :
    Robust (contamination P ε) ⟨1, zero_lt_one, le_rfl⟩ d B s K x ↔
      x ∈ Set.Icc 0 K ∧ ∀ ω, ε.val * excess d B s K x ω +
        (1 - ε.val) * P.expect (excess d B s K x) ≤ 0 := by
  classical
  let L := excess d B s K x
  rw [robust_iff _ _ _ hs]
  apply and_congr_right
  intro _
  have test (R : FinDist Ω) :
      tailRisk (FinDist.mixture ε R P) ⟨1, zero_lt_one, le_rfl⟩ d B s (K - x) ≤
        tailBaseline (FinDist.mixture ε R P) ⟨1, zero_lt_one, le_rfl⟩ d K ↔
      ε.val * R.expect L + (1 - ε.val) * P.expect L ≤ 0 := by
    rw [tailRisk, tailBaseline, cvar_full, cvar_full, ← sub_nonpos, ← FinDist.expect_sub]
    change (FinDist.mixture ε R P).expect L ≤ 0 ↔ _
    rw [FinDist.expect_mixture, smul_eq_mul, smul_eq_mul]
  constructor
  · intro h ω
    have he := (test (FinDist.pure ω)).mp (h _ ⟨FinDist.pure ω, rfl⟩)
    rwa [FinDist.expect_pure] at he
  · intro h
    rintro _ ⟨R, rfl⟩
    apply (test R).mpr
    obtain ⟨a, _⟩ := P.exists_pmf_pos
    obtain ⟨ω, _, hm⟩ := Finset.exists_max_image Finset.univ L ⟨a, Finset.mem_univ a⟩
    have hu : R.expect L ≤ L ω :=
      (R.expect_mono _ (fun _ ↦ L ω) (fun i ↦ hm i (Finset.mem_univ _))).trans_eq
        (R.expect_const _)
    exact (add_le_add (mul_le_mul_of_nonneg_left hu ε.property.1) le_rfl).trans (h ω)

/-- If the nominal mean change m is nonpositive but a worst path incurs extra
loss M > 0, the exact tolerable contamination fraction is -m / (M - m). -/
theorem contamination_radius (hs : s ∈ Set.Icc 0 B.energy) (P : FinDist Ω)
    (ε : unitInterval) {x : ℝ} (hx : x ∈ Set.Icc 0 K) {ω : Ω}
    (hw : ∀ i, excess d B s K x i ≤ excess d B s K x ω)
    (hp : 0 < excess d B s K x ω) (hm : P.expect (excess d B s K x) ≤ 0) :
    Robust (contamination P ε) ⟨1, zero_lt_one, le_rfl⟩ d B s K x ↔
      ε.val ≤ -P.expect (excess d B s K x) /
        (excess d B s K x ω - P.expect (excess d B s K x)) := by
  rw [contamination_iff d hs, and_iff_right hx, le_div_iff₀ (sub_pos.mpr (hm.trans_lt hp))]
  constructor
  · intro h
    linarith only [h ω]
  · intro h i
    linarith only [h, mul_le_mul_of_nonneg_left (hw i) ε.property.1]

/-- In the two-hour example, a probability interval for a prolonged shortage
reduces to its upper endpoint. The full-tail case τ = 1 gives robust mean credit. -/
theorem two_hour_robust (lo hi : unitInterval) (hle : lo ≤ hi) (x : ℝ) :
    let A : Battery := ⟨2, 2, 2, 1, by norm_num, by norm_num, by norm_num,
      by norm_num [Set.mem_Ioc]⟩
    let v : Bool → Fin 2 → ℝ := fun w ↦ ![7, if w then 7 else 2]
    let D := fun p : unitInterval ↦ FinDist.mixture p (FinDist.pure true) (FinDist.pure false)
    Robust (D '' Set.Icc lo hi) τ v A 2 5 x ↔
      x ∈ Set.Icc 0 (2 / (1 + min 1 (hi.val / τ.val))) := by
  intro A v D
  have hs : (2 : ℝ) ∈ Set.Icc 0 A.energy := by norm_num [Set.mem_Icc, A]
  rw [robust_iff _ _ _ hs]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx.1, (two_hour_tail_credit τ hi x).mp (h _ ⟨hi, ⟨hle, le_rfl⟩, rfl⟩)⟩
  · rintro ⟨hx, h⟩
    have hn (p : unitInterval) : 0 ≤ min 1 (p.val / τ.val) :=
      le_min zero_le_one (div_nonneg p.property.1 τ.property.1.le)
    refine ⟨⟨hx, h.trans ?_⟩, ?_⟩
    · rw [div_le_iff₀ (by linarith [hn hi])]
      linarith [hn hi]
    · rintro _ ⟨p, hp, rfl⟩
      apply (two_hour_tail_credit τ p x).mpr
      exact h.trans (div_le_div_of_nonneg_left (by norm_num) (by linarith [hn p])
        (add_le_add le_rfl (min_le_min le_rfl
          (div_le_div_of_nonneg_right hp.2 τ.property.1.le))))

end MathEconLibExamples.FirmCapacity.Battery
