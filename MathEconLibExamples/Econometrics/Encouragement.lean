/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

public import MathEconLib.Econometrics.CausalInference.GrossFlow
public import MathEconLib.Probability.FinDist.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Option

/-!
# Encouraging one of several programs, and guaranteeing a minimum dose

Two applications of the same compliance predicates, one with an unordered treatment and one with a
continuous dose.

**Several programs.** Each person chooses one program from `T`. The instrument either makes no offer
or offers a voucher for one program. A type records the program chosen without an offer and whether
the person takes up an offer. A voucher moves people into the offered program from several others,
so the treatment satisfies the unordered monotonicity of Heckman and Pinto (2018), over all pairs of
instrument values. With at least three programs, no linear order on the programs gives a common
direction, even if everyone takes up offers and each voucher is compared only with the no-offer arm.
The probability of switching programs is nevertheless recovered from the program shares, for any law
of types. In a trial that randomizes the vouchers, the observed shares give the inflow to each
program. The setting is in the spirit of the car vouchers in Heckman and Pinto (2018);
the response types here are chosen for a short illustration and are not theirs.

**A guaranteed dose.** Each person has a desired dose, and the instrument is a guaranteed minimum.
The received dose is monotone in the guarantee, with real doses and real instrument values. This is
the same as no exit from any upper threshold event. For any finite law of types, the share of people
who newly meet a dose threshold is the increase in the share who meet it. Thresholds overlap, and
the formula holds for each of them separately.

## References

James J. Heckman and Rodrigo Pinto (2018), *Unordered Monotonicity*, *Econometrica* **86**(1), 1–35.
[DOI: 10.3982/ECTA13777](https://doi.org/10.3982/ECTA13777). Assumption A-3.
-/

@[expose] public section

open MathEconLib.CausalInference MathEconLib.Probability

namespace MathEconLib.Examples.CausalInference.Encouragement

open PotentialResponse

/-! ### Several programs -/

section Programs

variable {T : Type*}

/-- The program received under an optional voucher. The type `(d, r)` chooses `d` without an offer,
and takes up any offered program exactly when `r = true`. -/
def program : PotentialResponse (Option T) (T × Bool) T
  | none, ω => ω.1
  | some t, ω => if ω.2 then t else ω.1

/-- The vouchers satisfy unordered monotonicity over all pairs of instrument values. -/
theorem program_eventwiseMonotone :
    EventwiseMonotone (program (T := T)) Set.univ (fun _ _ ↦ True) fun t ↦ {t} := by
  classical
  intro z z' _ t
  rw [noExit_or_noExit_iff]
  rintro ⟨⟨⟨d, r⟩, -, h₁, h₂⟩, ⟨d', r'⟩, -, h₃, h₄⟩
  cases z <;> cases z' <;> cases r <;> cases r' <;> simp_all [program]

/-- Offers of three programs to people who take them up admit no common direction. Compare the
no-offer arm with the three single-program vouchers, for the types that choose one of these programs
without an offer and take up any offer. In any linear order, the voucher for the middle program
raises some of these types and lowers others. -/
theorem not_program_uniformlyMonotone_Ici [LinearOrder T] {a b c : T} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) :
    ¬ UniformlyMonotone program {(a, true), (b, true), (c, true)}
      (fun z z' ↦ z = none ∧ z' ∈ ({some a, some b, some c} : Set (Option T))) Set.Ici := by
  have key {S : Set (T × Bool)} {E : Option T → Option T → Prop} {l m u : T} (hlm : l < m)
      (hmu : m < u) (hl : (l, true) ∈ S) (hu : (u, true) ∈ S) (hE : E none (some m)) :
      ¬ UniformlyMonotone program S E Set.Ici := by
    rw [uniformlyMonotone_Ici_iff]
    intro h
    rcases h hE with h | h
    · exact absurd (h _ hu) (not_le.2 hmu)
    · exact absurd (h _ hl) (not_le.2 hlm)
  rcases lt_or_gt_of_ne hab with h₁ | h₁ <;> rcases lt_or_gt_of_ne hbc with h₂ | h₂ <;>
    rcases lt_or_gt_of_ne hac with h₃ | h₃
  · exact key h₁ h₂ (by simp) (by simp) (by simp)
  · exact absurd (h₁.trans h₂) h₃.not_gt
  · exact key h₃ h₂ (by simp) (by simp) (by simp)
  · exact key h₃ h₁ (by simp) (by simp) (by simp)
  · exact key h₁ h₃ (by simp) (by simp) (by simp)
  · exact key h₂ h₃ (by simp) (by simp) (by simp)
  · exact absurd (h₂.trans h₁) h₃.not_gt
  · exact key h₂ h₁ (by simp) (by simp) (by simp)

/-- For any law of types and any two instrument values, the probability of switching programs is
the total variation distance between the program shares. -/
theorem probEvent_switch_program [Fintype T] [DecidableEq T] (μ : FinDist (T × Bool))
    (z z' : Option T) :
    μ.probEvent {ω | program z ω ≠ program z' ω} =
      (μ.map (program z)).tv (μ.map (program z')) :=
  (program_eventwiseMonotone.mono (Set.subset_univ _) fun _ _ ↦ id).probEvent_switch_eq (q := id)
    trivial

/-- For any law of types, the share of people entering a program is its increase in
share, or zero if its share falls. -/
theorem probEvent_inflow_program [Fintype T] [DecidableEq T] (μ : FinDist (T × Bool))
    (z z' : Option T) (t : T) :
    μ.probEvent {ω | program z ω ≠ t ∧ program z' ω = t} =
      max ((μ.map (program z')).pmf t - (μ.map (program z)).pmf t) 0 :=
  (program_eventwiseMonotone.mono (Set.subset_univ _) fun _ _ ↦ id).probEvent_inflow_eq (q := id)
    trivial t

/-- In a trial that randomizes the vouchers, the share of people whom a change of offer brings into
a program is the increase in its observed share, or zero if the share falls. The law `P` describes
the offer and the type, and `t` is the observed program. -/
theorem probEvent_inflow_program_eq_observed [Fintype T] [DecidableEq T] {μ : FinDist (T × Bool)}
    {π : FinDist (Option T)} {P : FinDist (Option T × T × Bool)} {t : Option T × T × Bool → T}
    (hindep : ∀ z ω, P.pmf (z, ω) = π.pmf z * μ.pmf ω)
    (hcons : ∀ x, 0 < P.pmf x → t x = program x.1 x.2) {z z' : Option T} (hz : 0 < π.pmf z)
    (hz' : 0 < π.pmf z') (s : T) :
    μ.probEvent {ω | program z ω ≠ s ∧ program z' ω = s} =
      max (P.probEvent {x | x.1 = z' ∧ t x = s} / P.probEvent {x | x.1 = z'} -
        P.probEvent {x | x.1 = z ∧ t x = s} / P.probEvent {x | x.1 = z}) 0 := by
  rw [probEvent_inflow_program, FinDist.map_pmf_eq_probEvent, FinDist.map_pmf_eq_probEvent]
  exact congrArg₂ (fun a b ↦ max (a - b) 0) (probEvent_observed_div_eq hindep hcons hz' {s}).symm
    (probEvent_observed_div_eq hindep hcons hz {s}).symm

/-- With three programs and uniformly distributed types, a voucher for the first program makes one
third of the population switch. -/
theorem probEvent_switch_uniform :
    (FinDist.uniform : FinDist (Fin 3 × Bool)).probEvent
      {ω | program none ω ≠ program (some 0) ω} = 1 / 3 := by
  have h : (Finset.univ.filter fun ω : Fin 3 × Bool ↦
      ω ∈ {ω | program none ω ≠ program (some 0) ω}).card = 2 := by decide
  simp only [FinDist.probEvent, ← FinDist.pmf_eq_coe, FinDist.uniform_pmf, Finset.sum_const, h]
  norm_num

end Programs

/-! ### A guaranteed dose -/

/-- The dose received by a person with desired dose `ω` under the guaranteed minimum `z`. -/
def dose : PotentialResponse ℝ ℝ ℝ :=
  fun z ω ↦ max z ω

/-- Raising the guarantee takes nobody below any dose threshold. -/
theorem dose_noExit_Ici {z z' : ℝ} (h : z ≤ z') (t : ℝ) :
    NoExit dose Set.univ (Set.Ici t) z z' :=
  forall_noExit_Ici_iff.2 (fun _ _ ↦ max_le_max_right _ h) t

/-- The dose has a common direction at every pair of guarantees. -/
theorem dose_uniformlyMonotone :
    UniformlyMonotone dose Set.univ (fun _ _ ↦ True) Set.Ici := fun z z' _ ↦
  (le_total z z').imp (fun h ↦ dose_noExit_Ici h) fun h ↦ dose_noExit_Ici h

/-- For any finite law of types with desired doses `w`, the share of people who newly meet the
threshold `t` when the guarantee rises is the increase in the share who meet it. -/
theorem probEvent_newly_meet {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (w : Ω → ℝ) {z z' : ℝ}
    (h : z ≤ z') (t : ℝ) :
    μ.probEvent {ω | dose z (w ω) ∉ Set.Ici t ∧ dose z' (w ω) ∈ Set.Ici t} =
      μ.probEvent {ω | dose z' (w ω) ∈ Set.Ici t} - μ.probEvent {ω | dose z (w ω) ∈ Set.Ici t} :=
  NoExit.probEvent_enter_eq (D := fun z ω ↦ dose z (w ω)) fun ω _ ↦
    dose_noExit_Ici h t (w ω) trivial

end MathEconLib.Examples.CausalInference.Encouragement
