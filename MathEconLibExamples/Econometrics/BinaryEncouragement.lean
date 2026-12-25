/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

public import MathEconLib.Econometrics.CausalInference.PotentialResponse
public import MathEconLib.Econometrics.Identification
public import MathEconLib.Probability.FinDist.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Binary encouragement with one-sided noncompliance

An experiment encourages one arm to take a binary treatment and observes a binary outcome.
A response type records treatment receipt in each arm and the outcome under each treatment.
Encouragement affects outcomes only through treatment. The data are the laws of treatment and
outcome within each arm, so both arms are taken to have positive probability.

Suppose nobody in the control arm receives treatment. The model includes defiers, but such data
give them probability zero. The average treatment effect need not be point identified, because
treated outcomes of never-takers are unobserved. It exceeds an observed quantity by the share `q` of
never-takers whose outcome would be one if treated, and `q` can be anything from zero to the share
of never-takers. The width of the sharp interval for the effect is therefore the share of
never-takers. The data restrict the effect and `q` jointly, which their separate ranges do not show.

The share of compliers equals the observed share treated with encouragement. When it is positive,
the effect on compliers is point identified. When it is zero, that effect is undefined, but the
interval for the average treatment effect remains sharp. The formula for the effect on compliers is
the ratio of the arms' differences in mean outcomes and in treatment shares, as in the theorem of
Imbens and Angrist (1994), which rules out defiers by assumption.

## References

Guido W. Imbens and Joshua D. Angrist (1994), [Identification and Estimation of Local Average
Treatment Effects](https://doi.org/10.2307/2951620).

Alexander Balke and Judea Pearl (1997), [Bounds on Treatment Effects from Studies with Imperfect
Compliance](https://doi.org/10.1080/01621459.1997.10474074), §§2–3. The finite response types follow
§2. The two inequalities that a compatible law requires are the inequalities (6) of §3 when nobody
in the control arm is treated. They are also among the inequalities (7), which hold under
monotonicity. Section 3 also states that, under monotonicity, the width of the bounds is the rate of
noncompliance.

The opening example and the joint set of targets come from the discussion of
[the econometrics roadmap](https://github.com/matheconlib/matheconlib/issues/914).
-/

@[expose] public section

open MathEconLib.CausalInference (PotentialResponse)
open MathEconLib.Identification MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.BinaryEncouragement

/-- Treatment receipt without and with encouragement, then the outcome without and with
treatment. -/
abbrev ResponseType := Bool × Bool × Bool × Bool

/-- Treatment receipt in an arm. The encouraged arm is `true`. -/
def receipt (t : ResponseType) (z : Bool) : Bool := if z then t.2.1 else t.1

/-- The potential outcome under a treatment. -/
def outcome (t : ResponseType) (d : Bool) : Bool := if d then t.2.2.2 else t.2.2.1

/-- The treatment and outcome recorded in an arm, composing the outcome response with
treatment receipt. -/
def recorded (z : Bool) (t : ResponseType) : Bool × Bool :=
  let treatment : PotentialResponse Bool ResponseType Bool := fun arm r ↦ receipt r arm
  let response : PotentialResponse Bool ResponseType Bool := fun d r ↦ outcome r d
  (treatment z t, PotentialResponse.comp response treatment z t)

/-- The law of treatment and outcome in each arm. Both arms draw from one law of response types, as
random assignment implies. -/
noncomputable def arms (P : FinDist ResponseType) (z : Bool) : FinDist (Bool × Bool) :=
  P.map (recorded z)

/-- The effect of treatment on the outcome, coded as zero or one. -/
def effect (t : ResponseType) : ℝ :=
  (if outcome t true then 1 else 0) - if outcome t false then 1 else 0

/-- The average treatment effect. -/
noncomputable def ate (P : FinDist ResponseType) : ℝ := P.expect effect

/-- The population share of never-takers whose outcome would be one if treated. -/
noncomputable def treatableShare (P : FinDist ResponseType) : ℝ :=
  P.expect fun t ↦ if t.1 = false ∧ t.2.1 = false ∧ t.2.2.2 = true then 1 else 0

/-- The population share of always-takers. -/
noncomputable def alwaysTakerShare (P : FinDist ResponseType) : ℝ :=
  P.expect fun t ↦ if t.1 = true ∧ t.2.1 = true then 1 else 0

/-- The population share of compliers. -/
noncomputable def complierShare (P : FinDist ResponseType) : ℝ :=
  P.expect fun t ↦ if t.1 = false ∧ t.2.1 = true then 1 else 0

/-- The average treatment effect among compliers. Without compliers it is undefined, and Lean's
convention for division by zero makes this value zero. The theorems below therefore assume that
their share is positive. -/
noncomputable def late (P : FinDist ResponseType) : ℝ :=
  (P.expect fun t ↦ if t.1 = false ∧ t.2.1 = true then effect t else 0) / complierShare P

/-! ### Observed cells -/

private theorem arms_apply (P : FinDist ResponseType) (z d y : Bool) :
    arms P z (d, y) = ∑ t, if recorded z t = (d, y) then P t else 0 := by
  rw [arms, FinDist.map_apply, Finset.sum_filter]

/-- If nobody in the control arm receives treatment, always-takers and defiers have probability
zero. The absence of defiers is then a consequence of the data. -/
theorem eq_zero_of_receipt {P : FinDist ResponseType} (hP : ∀ y, arms P false (true, y) = 0)
    {t : ResponseType} (ht : receipt t false = true) : P t = 0 := by
  have h := hP (outcome t true)
  rw [arms_apply, Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ by
    split_ifs
    exacts [P.nonneg t, le_rfl]] at h
  simpa [recorded, ht] using h t (Finset.mem_univ t)

/-- Two nonnegative margins with a common total have a nonnegative two-by-two table. -/
private theorem exists_table {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c) (hbc : b ≤ c) :
    ∃ m : ℝ, 0 ≤ m ∧ m ≤ a ∧ m ≤ b ∧ a + b ≤ c + m := by
  rcases le_total a b with h | h
  · exact ⟨a, ha, le_rfl, h, by linarith⟩
  · exact ⟨b, hb, h, le_rfl, by linarith⟩

/-- The masses of a law satisfying one-sided noncompliance. The numbers `k` and `m` are the joint
masses of two unit outcomes among never-takers and compliers. -/
private def mass (p : Bool → FinDist (Bool × Bool)) (q k m : ℝ) : ResponseType → ℝ
  | (true, _, _, _) => 0
  | (false, false, true, true) => k
  | (false, false, true, false) => p true (false, true) - k
  | (false, false, false, true) => q - k
  | (false, false, false, false) => p true (false, false) - q + k
  | (false, true, true, true) => m
  | (false, true, true, false) => p false (false, true) - p true (false, true) - m
  | (false, true, false, true) => p true (true, true) - m
  | (false, true, false, false) =>
      p true (true, false) - (p false (false, true) - p true (false, true)) + m

private theorem cells_sum (p : FinDist (Bool × Bool)) :
    p (true, true) + p (true, false) + (p (false, true) + p (false, false)) = 1 := by
  have h := p.sum_one
  simpa only [FinDist.pmf_eq_coe, Fintype.sum_prod_type, Fintype.sum_bool] using h

/-- With one-sided noncompliance, the data restrict the average treatment effect and the share `q`
to a segment. The set is empty when an untreated cell is larger with encouragement than without. -/
theorem identifiedSet_ate_treatableShare {p : Bool → FinDist (Bool × Bool)}
    (hp : ∀ y, p false (true, y) = 0) :
    identifiedSet Set.univ arms (fun P ↦ (ate P, treatableShare P)) p =
      {x | (∀ y, p true (false, y) ≤ p false (false, y)) ∧
        x.2 ∈ Set.Icc 0 (p true (false, false) + p true (false, true)) ∧
        x.1 = p true (true, true) - p false (false, true) + x.2} := by
  have h1 := cells_sum (p true)
  have h0 := cells_sum (p false)
  rw [hp, hp] at h0
  ext ⟨e, q⟩
  simp only [mem_identifiedSet, Set.mem_univ, true_and, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨P, rfl, rfl, rfl⟩
    have nn := P.nonneg
    have t1 := hp true
    have t0 := hp false
    simp only [Prod.forall, Bool.forall_bool, FinDist.pmf_eq_coe] at nn
    casesm* _ ∧ _
    simp [arms_apply, recorded, receipt, outcome, Fintype.sum_prod_type] at t1 t0
    refine ⟨Bool.forall_bool.mpr ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      simp [arms_apply, ate, treatableShare, FinDist.expect_eq_sum, recorded, receipt, outcome,
        effect, Fintype.sum_prod_type] <;> linarith
  · rintro ⟨hc, ⟨hq0, hq1⟩, rfl⟩
    have n1 (x) : 0 ≤ p true x := (p true).nonneg x
    obtain ⟨k, hk0, hk1, hk2, hk3⟩ := exists_table (n1 (false, true)) hq0
      (c := p true (false, false) + p true (false, true)) (by linarith [n1 (false, false)]) hq1
    obtain ⟨m, hm0, hm1, hm2, hm3⟩ := exists_table
      (a := p false (false, true) - p true (false, true)) (b := p true (true, true))
      (c := p true (true, true) + p true (true, false)) (sub_nonneg.mpr (hc true))
      (n1 _) (by linarith [hc false]) (by linarith [n1 (true, false)])
    let P : FinDist ResponseType := ⟨mass p q k m, by
      rintro ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> simp only [mass] <;> linarith [hc false, hc true], by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, mass]; linarith⟩
    have hP (t) : P t = mass p q k m t := rfl
    refine ⟨P, ?_, ?_, ?_⟩
    · funext z
      refine Subtype.ext (funext fun ⟨d, y⟩ ↦ ?_)
      change arms P z (d, y) = p z (d, y)
      rw [arms_apply]
      cases z <;> cases d <;> cases y <;>
        simp [hP, recorded, receipt, outcome, Fintype.sum_prod_type, mass, hp]
      linarith
    · simp [ate, FinDist.expect_eq_sum, hP, effect, outcome, Fintype.sum_prod_type, mass]
      linarith
    · simp [treatableShare, FinDist.expect_eq_sum, hP, Fintype.sum_prod_type, mass]

/-- When some law fits the data, the average treatment effect can be anything in an interval as wide
as the share untreated with encouragement. Compliers need not exist. -/
theorem identifiedSet_ate {p : Bool → FinDist (Bool × Bool)}
    (hp : ∀ y, p false (true, y) = 0) (hc : ∀ y, p true (false, y) ≤ p false (false, y)) :
    identifiedSet Set.univ arms ate p =
      Set.Icc (p true (true, true) - p false (false, true))
        (p true (true, true) - p false (false, true) +
          (p true (false, false) + p true (false, true))) := by
  have joint (x) := Set.ext_iff.mp (identifiedSet_ate_treatableShare hp) x
  simp only [mem_identifiedSet, Set.mem_univ, true_and, Set.mem_ofPred_eq] at joint
  ext e
  simp only [mem_identifiedSet, Set.mem_univ, true_and]
  constructor
  · rintro ⟨P, rfl, rfl⟩
    obtain ⟨_, ⟨h0, h1⟩, h⟩ := (joint _).mp ⟨P, rfl, rfl⟩
    constructor <;> dsimp only at * <;> linarith
  · rintro ⟨h0, h1⟩
    obtain ⟨P, hP, h⟩ := (joint (e, e - (p true (true, true) - p false (false, true)))).mpr
      ⟨hc, ⟨by dsimp only; linarith, by dsimp only; linarith⟩, by dsimp only; linarith⟩
    exact ⟨P, hP, (Prod.ext_iff.mp h).1⟩

/-- The share of compliers is the share treated with encouragement. -/
theorem complierShare_eq {P : FinDist ResponseType} (hP : ∀ y, arms P false (true, y) = 0) :
    complierShare P = arms P true (true, true) + arms P true (true, false) := by
  have hz (b c d : Bool) : P (true, b, c, d) = 0 :=
    eq_zero_of_receipt hP (by simp [receipt])
  simp [complierShare, arms_apply, FinDist.expect_eq_sum, recorded, receipt, outcome,
    Fintype.sum_prod_type, hz]
  linarith

/-- When somebody is treated with encouragement, the effect on compliers is the difference in mean
outcomes between the arms divided by the share treated with encouragement. -/
theorem late_eq {P : FinDist ResponseType} (hP : ∀ y, arms P false (true, y) = 0)
    (hpos : 0 < arms P true (true, true) + arms P true (true, false)) :
    late P = (arms P true (true, true) + arms P true (false, true) - arms P false (false, true)) /
      (arms P true (true, true) + arms P true (true, false)) := by
  rw [late, complierShare_eq hP, div_left_inj₀ hpos.ne']
  have hz (b c d : Bool) : P (true, b, c, d) = 0 :=
    eq_zero_of_receipt hP (by simp [receipt])
  simp [arms_apply, FinDist.expect_eq_sum, recorded, receipt, outcome, effect,
    Fintype.sum_prod_type, hz]
  linarith

/-- When some law fits the data and somebody is treated with encouragement, the effect on compliers
is a single number and the average treatment effect is an interval. Every pair of the two is
attained. -/
theorem identifiedSet_late_ate {p : Bool → FinDist (Bool × Bool)}
    (hp : ∀ y, p false (true, y) = 0) (hc : ∀ y, p true (false, y) ≤ p false (false, y))
    (hpos : 0 < p true (true, true) + p true (true, false)) :
    identifiedSet Set.univ arms (fun P ↦ (late P, ate P)) p =
      {(p true (true, true) + p true (false, true) - p false (false, true)) /
          (p true (true, true) + p true (true, false))} ×ˢ
        Set.Icc (p true (true, true) - p false (false, true))
          (p true (true, true) - p false (false, true) +
            (p true (false, false) + p true (false, true))) := by
  rw [← identifiedSet_ate hp hc]
  ext ⟨l, e⟩
  simp only [mem_identifiedSet, Set.mem_univ, true_and, Set.mem_prod, Set.mem_singleton_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨P, rfl, rfl, rfl⟩
    exact ⟨late_eq hp hpos, P, rfl, rfl⟩
  · rintro ⟨rfl, P, rfl, rfl⟩
    exact ⟨P, rfl, late_eq hp hpos, rfl⟩

/-! ### An experiment with a positive effect -/

/-- Nobody in the control arm has treatment or a positive outcome. Half the encouraged arm has
both, and the other half has neither. -/
noncomputable def trial : Bool → FinDist (Bool × Bool)
  | false => FinDist.pure (false, false)
  | true => ⟨fun x ↦ if x.1 = x.2 then 1 / 2 else 0, fun x ↦ by positivity, by
      norm_num [Fintype.sum_prod_type]⟩

private theorem trial_control (x : Bool × Bool) :
    trial false x = if (false, false) = x then 1 else 0 := FinDist.pure_apply _ x

private theorem trial_encouraged (x : Bool × Bool) :
    trial true x = if x.1 = x.2 then 1 / 2 else 0 := rfl

/-- The average treatment effect exceeds one half by exactly the unobserved share. -/
theorem trial_joint :
    identifiedSet Set.univ arms (fun P ↦ (ate P, treatableShare P)) trial =
      {x | x.1 = 1 / 2 + x.2 ∧ x.2 ∈ Set.Icc 0 (1 / 2)} := by
  rw [identifiedSet_ate_treatableShare (by simp [trial_control])]
  ext x
  norm_num [trial_control, trial_encouraged, and_comm]

/-- The average treatment effect among compliers is one, while the average treatment effect in the
population can be anything from one half to one. -/
theorem trial_late_ate :
    identifiedSet Set.univ arms (fun P ↦ (late P, ate P)) trial = {1} ×ˢ Set.Icc (1 / 2) 1 := by
  rw [identifiedSet_late_ate (by simp [trial_control])
    (by norm_num [trial_control, trial_encouraged]) (by norm_num [trial_encouraged])]
  norm_num [trial_control, trial_encouraged]

/-- The same laws that leave the average treatment effect in an interval contain no
always-takers. -/
theorem trial_alwaysTakerShare_ate :
    identifiedSet Set.univ arms (fun P ↦ (alwaysTakerShare P, ate P)) trial =
      {0} ×ˢ Set.Icc (1 / 2) 1 := by
  have zero {P} (hP : arms P = trial) : alwaysTakerShare P = 0 := by
    rw [alwaysTakerShare, FinDist.expect_eq_sum]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    split_ifs with h
    · have h0 : P t = 0 := eq_zero_of_receipt (by simp [hP, trial_control]) h.1
      exact (congrArg (· • (1 : ℝ)) h0).trans (zero_smul ℝ 1)
    · exact smul_zero _
  have h (x) := Set.ext_iff.mp trial_late_ate x
  simp only [mem_identifiedSet, Set.mem_univ, true_and, Set.mem_prod, Set.mem_singleton_iff,
    Prod.ext_iff] at h
  ext ⟨s, e⟩
  simp only [mem_identifiedSet, Set.mem_univ, true_and, Set.mem_prod, Set.mem_singleton_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨P, hP, rfl, rfl⟩
    exact ⟨zero hP, ((h (late P, ate P)).mp ⟨P, hP, rfl, rfl⟩).2⟩
  · rintro ⟨rfl, he⟩
    obtain ⟨P, hP, _, h'⟩ := (h (1, e)).mpr ⟨rfl, he⟩
    exact ⟨P, hP, zero hP, h'⟩

/-! ### An experiment without compliers -/

/-- Nobody is treated in either arm, and both arms have the outcome law `r`. -/
noncomputable def untreated (r : FinDist Bool) : Bool → FinDist (Bool × Bool) :=
  fun _ ↦ r.map (Prod.mk false)

private theorem untreated_apply (r : FinDist Bool) (z d y : Bool) :
    untreated r z (d, y) = if d then 0 else r y := by
  cases d <;> cases y <;> simp [untreated, FinDist.map_apply, Finset.sum_filter]

/-- Every law producing this table has no compliers, so their average effect is undefined. -/
theorem untreated_complierShare {r : FinDist Bool} {P : FinDist ResponseType}
    (hP : arms P = untreated r) : complierShare P = 0 := by
  rw [complierShare_eq (by simp [hP, untreated_apply])]
  simp [hP, untreated_apply]

/-- The average treatment effect is still sharply bounded, by an interval of width one. -/
theorem untreated_ate (r : FinDist Bool) :
    identifiedSet Set.univ arms ate (untreated r) = Set.Icc (-r true) (1 - r true) := by
  have h : r true + r false = 1 := by simpa using r.sum_one
  rw [identifiedSet_ate (by simp [untreated_apply]) (by simp [untreated_apply])]
  simp only [untreated_apply, ite_true, Bool.false_eq_true, ite_false]
  congr 1 <;> linarith

/-! ### An experiment with perfect compliance -/

/-- Nobody is treated in the control arm, everybody is treated in the encouraged arm, and the arms
have outcome laws `r₀` and `r₁`. -/
noncomputable def compliant (r₀ r₁ : FinDist Bool) (z : Bool) : FinDist (Bool × Bool) :=
  (if z then r₁ else r₀).map (Prod.mk z)

private theorem compliant_apply (r₀ r₁ : FinDist Bool) (z d y : Bool) :
    compliant r₀ r₁ z (d, y) = if d = z then (if z then r₁ else r₀) y else 0 := by
  cases z <;> cases d <;> cases y <;> simp [compliant, FinDist.map_apply, Finset.sum_filter]

/-- Without never-takers, the average treatment effect is point identified by the difference in mean
outcomes. -/
theorem compliant_ate (r₀ r₁ : FinDist Bool) :
    identifiedSet Set.univ arms ate (compliant r₀ r₁) = {r₁ true - r₀ true} := by
  rw [identifiedSet_ate (by simp [compliant_apply]) (by simp [compliant_apply])]
  simp [compliant_apply]

/-! ### An impossible experiment -/

/-- Everybody is untreated, but the outcome is one exactly when encouraged. -/
noncomputable def impossible (z : Bool) : FinDist (Bool × Bool) := FinDist.pure (false, z)

/-- No law of response types produces the impossible table, whatever the target. -/
theorem impossible_identifiedSet {Target : Type*} (T : FinDist ResponseType → Target) :
    identifiedSet Set.univ arms T impossible = ∅ := by
  have h := identifiedSet_ate_treatableShare (p := impossible)
    (by simp [impossible])
  rw [identifiedSet_eq_empty_iff]
  rintro ⟨P, -, hP⟩
  have := (h.subset (mem_identifiedSet.mpr ⟨P, Set.mem_univ _, hP, rfl⟩)).1 true
  norm_num [impossible, FinDist.pure_apply] at this

end MathEconLib.Examples.Econometrics.BinaryEncouragement
