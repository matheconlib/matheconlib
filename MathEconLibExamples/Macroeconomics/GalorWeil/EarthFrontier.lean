/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EarthDynamics

/-!
# The service frontier and attainable standards

The flow required for a service standard separates an irreducible term from a
term reduced by knowledge. Knowledge grows without bound even with a positive
irreducible term. Consequently every strict standard below the physical ceiling
is eventually attained, and no standard at or above that ceiling is exceeded.
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth

def required (A μ a C : ℝ) := μ * C + C ^ 2 / (2 * A ^ 2 * weight a)

theorem services_pos {A μ a S : ℝ} (hA : 0 < A) (hμ : 0 ≤ μ) (hS : 0 < S) :
    0 < services A μ a S :=
  mul_pos (mul_pos hA (weight_pos a)) (activity_pos hA hμ hS)

theorem required_at_services {A μ a S : ℝ}
    (hA : 0 < A) (hμ : 0 ≤ μ) (hS : 0 < S) :
    required A μ a (services A μ a S) = S := by
  have hAne := ne_of_gt hA
  have hwne := ne_of_gt (weight_pos a)
  calc
    _ = useAt A μ a (activity A μ a S) := by
      unfold required services useAt
      field_simp
      ring
    _ = S := activity_clears hA hμ hS

theorem required_strict_mono {A μ a C D : ℝ}
    (hA : 0 < A) (hμ : 0 ≤ μ) (hC : 0 ≤ C) (hCD : C < D) :
    required A μ a C < required A μ a D := by
  have hw := weight_pos a
  have hden : 0 < 2 * A ^ 2 * weight a := by positivity
  have hsq : C ^ 2 < D ^ 2 := by nlinarith
  have hd := (div_lt_div_iff_of_pos_right hden).mpr hsq
  have hm := mul_le_mul_of_nonneg_left hCD.le hμ
  unfold required
  linarith

theorem required_mono {A μ a C D : ℝ}
    (hA : 0 < A) (hμ : 0 ≤ μ) (hC : 0 ≤ C) (hCD : C ≤ D) :
    required A μ a C ≤ required A μ a D := by
  rcases hCD.eq_or_lt with h | h
  · rw [h]
  · exact (required_strict_mono hA hμ hC h).le

theorem service_standard_iff {A μ a S C : ℝ}
    (hA : 0 < A) (hμ : 0 ≤ μ) (hS : 0 < S) (hC : 0 ≤ C) :
    C ≤ services A μ a S ↔ required A μ a C ≤ S := by
  have hp := services_pos (a := a) hA hμ hS
  have heq := required_at_services (a := a) hA hμ hS
  constructor
  · intro h
    exact (required_mono hA hμ hC h).trans heq.le
  · intro h
    by_contra hn
    have hh := required_strict_mono (a := a) hA hμ hp.le (lt_of_not_ge hn)
    linarith

theorem strict_service_standard_iff {A μ a S C : ℝ}
    (hA : 0 < A) (hμ : 0 ≤ μ) (hS : 0 < S) (hC : 0 ≤ C) :
    C < services A μ a S ↔ required A μ a C < S := by
  have hp := services_pos (a := a) hA hμ hS
  have heq := required_at_services (a := a) hA hμ hS
  constructor
  · intro h
    exact (required_strict_mono hA hμ hC h).trans_le heq.le
  · intro h
    by_contra hn
    have hh := required_mono (a := a) hA hμ hp.le (le_of_not_gt hn)
    linarith

theorem required_antitone_knowledge {A D μ a C : ℝ}
    (hA : 0 < A) (hAD : A ≤ D) : required D μ a C ≤ required A μ a C := by
  have hw := weight_pos a
  have hden : 0 < 2 * A ^ 2 * weight a := by positivity
  have hsq : A ^ 2 ≤ D ^ 2 := by nlinarith
  have hdenle : 2 * A ^ 2 * weight a ≤ 2 * D ^ 2 * weight a := by
    nlinarith
  have hdiv := div_le_div_of_nonneg_left (sq_nonneg C) hden hdenle
  unfold required
  linarith

theorem services_mono_knowledge {A D μ a S : ℝ}
    (hA : 0 < A) (hAD : A ≤ D) (hμ : 0 ≤ μ) (hS : 0 < S) :
    services A μ a S ≤ services D μ a S := by
  apply (service_standard_iff (hA.trans_le hAD) hμ hS (services_pos hA hμ hS).le).mpr
  exact (required_antitone_knowledge hA hAD).trans (required_at_services hA hμ hS).le

theorem knowledge_increment (μ a S g A : ℝ) :
    nextKnowledge μ a S g A = A + g * a * services A μ a S / weight a := by
  have hwne := ne_of_gt (weight_pos a)
  unfold nextKnowledge services
  field_simp

theorem knowledge_linear_lower {μ a S g A₀ : ℝ}
    (hA : 0 < A₀) (hμ : 0 ≤ μ) (hS : 0 < S) (ha : 0 < a) (hg : 0 < g)
    (t : ℕ) :
    A₀ + (t : ℝ) * (g * a * services A₀ μ a S / weight a) ≤ knowledge μ a S g A₀ t := by
  let d := g * a * services A₀ μ a S / weight a
  have hd : 0 < d :=
    div_pos (mul_pos (mul_pos hg ha) (services_pos hA hμ hS)) (weight_pos a)
  change A₀ + (t : ℝ) * d ≤ _
  induction t with
  | zero => simp [knowledge_initial]
  | succ t ih =>
    have hinitial : A₀ ≤ knowledge μ a S g A₀ t := by
      have ht : 0 ≤ (t : ℝ) * d := mul_nonneg (Nat.cast_nonneg t) hd.le
      linarith
    have hs := services_mono_knowledge (a := a) hA hinitial hμ hS
    have hstep : d ≤ g * a * services (knowledge μ a S g A₀ t) μ a S / weight a :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (mul_pos hg ha).le)
        (weight_pos a).le
    rw [knowledge_succ, knowledge_increment]
    push_cast
    nlinarith

theorem knowledge_eventually_above {μ a S g A₀ : ℝ}
    (hA : 0 < A₀) (hμ : 0 ≤ μ) (hS : 0 < S) (ha : 0 < a) (hg : 0 < g)
    (y : ℝ) : ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → y < knowledge μ a S g A₀ t := by
  let d := g * a * services A₀ μ a S / weight a
  have hd : 0 < d :=
    div_pos (mul_pos (mul_pos hg ha) (services_pos hA hμ hS)) (weight_pos a)
  obtain ⟨t₀, ht₀⟩ := exists_nat_gt ((y - A₀) / d)
  refine ⟨t₀, ?_⟩
  intro t ht
  have hcast : (t₀ : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hlt := (div_lt_iff₀ hd).mp (ht₀.trans_le hcast)
  have hbound := knowledge_linear_lower hA hμ hS ha hg t
  change A₀ + (t : ℝ) * d ≤ _ at hbound
  linarith

/-- A nonnegative aggregate service standard is eventually strictly exceeded
exactly when its irreducible resource claim leaves strictly positive slack. -/
theorem eventual_service_standard_iff {μ a S g A₀ C : ℝ}
    (hA : 0 < A₀) (hμ : 0 ≤ μ) (hS : 0 < S) (ha : 0 < a)
    (hg : 0 < g) (hC : 0 ≤ C) :
    (∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      C < services (knowledge μ a S g A₀ t) μ a S) ↔ μ * C < S := by
  constructor
  · rintro ⟨t₀, ht₀⟩
    have hAt := knowledge_pos hA hμ hS ha hg t₀
    have hreq := (strict_service_standard_iff hAt hμ hS hC).mp (ht₀ t₀ le_rfl)
    have hw := weight_pos a
    have hn : 0 ≤ C ^ 2 / (2 * (knowledge μ a S g A₀ t₀) ^ 2 * weight a) := by positivity
    unfold required at hreq
    linarith
  · intro hslack
    let δ := S - μ * C
    have hδ : 0 < δ := sub_pos.mpr hslack
    have hw := weight_pos a
    have hd : 0 < 2 * weight a * δ := by positivity
    obtain ⟨t₀, ht₀⟩ := knowledge_eventually_above hA hμ hS ha hg
      (1 + C ^ 2 / (2 * weight a * δ))
    refine ⟨t₀, ?_⟩
    intro t ht
    have hAt := knowledge_pos hA hμ hS ha hg t
    apply (strict_service_standard_iff hAt hμ hS hC).mpr
    have hy := ht₀ t ht
    have hquot : 0 ≤ C ^ 2 / (2 * weight a * δ) := div_nonneg (sq_nonneg C) hd.le
    have hone : 1 < knowledge μ a S g A₀ t := by linarith
    have hless : C ^ 2 / (2 * weight a * δ) < knowledge μ a S g A₀ t := by linarith
    have hfirst := (div_lt_iff₀ hd).mp hless
    have hsquare : knowledge μ a S g A₀ t ≤ (knowledge μ a S g A₀ t) ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hsquare hd.le
    have hden : 0 < 2 * (knowledge μ a S g A₀ t) ^ 2 * weight a := by positivity
    have hlast : C ^ 2 / (2 * (knowledge μ a S g A₀ t) ^ 2 * weight a) < δ := by
      apply (div_lt_iff₀ hden).mpr
      calc
        _ < knowledge μ a S g A₀ t * (2 * weight a * δ) := hfirst
        _ ≤ (knowledge μ a S g A₀ t) ^ 2 * (2 * weight a * δ) := hmul
        _ = δ * (2 * (knowledge μ a S g A₀ t) ^ 2 * weight a) := by ring
    unfold required
    dsimp [δ] at hlast
    linarith

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth
end
