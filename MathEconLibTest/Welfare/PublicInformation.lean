/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Welfare.PublicInformation
public import Mathlib.Tactic

/-!
# Conflicting information preferences

Two agents want opposite actions in each state. Both benefit from revelation in their separate
decision problems, but the common action's total payoff is always one. No common policy can
strictly Pareto improve on the pooled half-half payoff.
-/

@[expose] public section

namespace MathEconLibTest.Welfare.PublicInformation

open MathEconLib MathEconLib.Welfare MathEconLib.Welfare.PublicInformation
open MathEconLib.Preferences MathEconLib.Probability

noncomputable def prior : FinDist Bool := FinDist.uniform

noncomputable def utility (i ω a : Bool) : ℝ :=
  if a = (if i then !ω else ω) then 1 else 0

noncomputable def pref (i : Bool) : Preference (Bool → Bool) :=
  Preference.ofUtility (policyValue prior id utility i)

theorem utility_sum (ω a : Bool) : utility false ω a + utility true ω a = 1 := by
  cases ω <;> cases a <;> norm_num [utility]

theorem common_sum (p : Bool → Bool) :
    policyValue prior id utility false p + policyValue prior id utility true p = 1 := by
  simp only [policyValue_eq_expect]
  rw [← FinDist.expect_add]
  have h : (fun ω ↦ utility false ω (p (id ω))) +
      (fun ω ↦ utility true ω (p (id ω))) = (fun _ ↦ (1 : ℝ)) := by
    funext ω
    exact utility_sum ω (p ω)
  rw [h, FinDist.expect_const]

theorem separate_optima (i : Bool) :
    policyValue prior id utility i (fun ω ↦ if i then !ω else ω) = 1 := by
  rw [policyValue_eq_expect]
  have h : (fun ω ↦ utility i ω (if i then !(id ω) else id ω)) = (fun _ ↦ (1 : ℝ)) := by
    funext ω
    simp [utility]
  rw [h, FinDist.expect_const]

theorem constant_half (i a : Bool) : policyValue prior id utility i (fun _ ↦ a) = 1/2 := by
  rw [policyValue_eq_expect, FinDist.expect_eq_sum, Fintype.univ_bool]
  cases i <;> cases a <;> norm_num [utility, prior, FinDist.uniform_pmf]

theorem no_joint_optimum (p : Bool → Bool) :
    ¬ (policyValue prior id utility false p = 1 ∧
      policyValue prior id utility true p = 1) := by
  intro h
  linarith [common_sum p, h.1, h.2]

theorem revealed_mass (r : Bool) : mass prior id r = 1/2 := by
  unfold mass prior
  rw [FinDist.probEvent_uniform]
  have hf : (Finset.univ.filter (fun ω : Bool ↦ ω ∈ {ω | id ω = r})) = {r} := by
    ext ω
    simp
  rw [hf]
  norm_num

theorem revealed_cell_value (i r a : Bool) :
    cellUtility prior id utility i r a = utility i r a := by
  have hr : 0 < mass prior id r := by rw [revealed_mass]; norm_num
  change (prior.conditionalOn {ω | id ω = r} hr).expect (fun ω ↦ utility i ω a) = _
  apply FinDist.expect_conditionalOn_of_forall_mem
  intro ω hω
  change ω = r at hω
  rw [hω]

theorem individual_benchmarks :
    IndividualOptima prior id utility Set.univ (fun i r ↦ if i then !r else r) := by
  intro i r
  refine (Choice.mem_maximizers
    (Preference.ofUtility (cellUtility prior id utility i r))).mpr ⟨Set.mem_univ _, fun a _ ↦ ?_⟩
  change cellUtility prior id utility i r a ≤
    cellUtility prior id utility i r (if i then !r else r)
  rw [revealed_cell_value, revealed_cell_value]
  cases i <;> cases r <;> cases a <;> norm_num [utility]

theorem no_common_cells :
    ¬ (∀ r, 0 < mass prior id r → ∃ a ∈ (Set.univ : Set Bool), ∀ i,
      a ∈ Choice.maximizers
        (Preference.ofUtility (cellUtility prior id utility i r)) Set.univ) := by
  intro h
  obtain ⟨p, _, hp⟩ :=
    (simultaneous_optima_iff prior id utility Set.univ_nonempty individual_benchmarks).mpr h
  exact no_joint_optimum p
    ⟨(hp false).trans (separate_optima false), (hp true).trans (separate_optima true)⟩

theorem pooled_pareto (a : Bool) : IsParetoEfficient pref Set.univ (fun _ ↦ a) := by
  refine (isParetoEfficient_iff _ _ _).mpr ⟨Set.mem_univ _, fun p _ h ↦ ?_⟩
  have hw (i : Bool) : policyValue prior id utility i (fun _ ↦ a) ≤
      policyValue prior id utility i p := (unanimousPreference_le_iff _ _ _).mp h.1 i
  obtain ⟨i, hi⟩ := h.2
  have hs : policyValue prior id utility i (fun _ ↦ a) <
      policyValue prior id utility i p :=
    (show (pref i).IsRepresentedBy (policyValue prior id utility i) from fun _ _ ↦
      Iff.rfl).lt_iff_lt.mp hi
  have h0 := hw false
  have h1 := hw true
  rw [constant_half] at h0 h1 hs
  cases i <;> linarith [common_sum p]

end MathEconLibTest.Welfare.PublicInformation
