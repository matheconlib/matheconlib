/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import MathEconLib.GameTheory.Strategic.Bayesian.CorrelatedExpansion
public import MathEconLibExamples.GameTheory.MatchingPennies
import Mathlib.Tactic.NormNum

/-!
# Information-expansion regressions for finite Bayes correlated equilibrium

These checks exercise the public statewise induction identity `Induces` and the expansion
characterization of obedience.

* A two-player coordination law with uniform marginals is induced by drawing the joint
  recommendation as extra signals and following it. No expansion with extra signals drawn
  independently across players induces it, even with mixed behavior.
* In matching pennies, uninformative extra signals with uniform mixing form an equilibrium of the
  expanded game. It induces the independent uniform rule, which is therefore obedient.
* A recommendation with a profitable switch is induced by no equilibrium of any finite expansion.
* A null original signal profile leaves its decision row unconstrained.
* A zero-prior state with positive original-signal mass distinguishes the statewise law from the
  ex-ante law: two rules with the same ex-ante law are never induced by the same pair.

The first and last fixtures were posted for discussion in #567 with a test-only `Induces`; here
they use the public definitions.
-/

@[expose] public noncomputable section

open MathEconLib.GameTheory MathEconLib.Probability MathEconLib.GameTheory.BayesCorrelated
open BigOperators

namespace MathEconLibTest.GameTheory.BayesCorrelatedExpansion

/-! ### Correlated recommendations for two players -/

/-- The action profile in which player `true` plays `x` and player `false` plays `y`. -/
def prof (x y : Bool) : Bool → Bool := fun i ↦ cond i x y

/-- Probability one half. -/
def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Both players play `true`, or both play `false`, each with probability one half. -/
def coordLaw : FinDist (Bool → Bool) :=
  FinDist.mixture half (FinDist.pure (prof true true)) (FinDist.pure (prof false false))

lemma prof_inj {x y x' y' : Bool} : prof x y = prof x' y' ↔ x = x' ∧ y = y' :=
  ⟨fun h ↦ ⟨congrFun h true, congrFun h false⟩, fun h ↦ by rw [h.1, h.2]⟩

/-- Mass of `coordLaw` at each action profile. -/
lemma coordLaw_apply (x y : Bool) : coordLaw (prof x y) = if x = y then 1 / 2 else 0 := by
  change (1 / 2 : ℝ) * (FinDist.pure (prof true true) : FinDist _) (prof x y) +
    (1 - 1 / 2) * (FinDist.pure (prof false false) : FinDist _) (prof x y) = _
  simp only [FinDist.pure_apply, prof_inj]
  cases x <;> cases y <;> norm_num

/-- No law of the form `f (a true) * g (a false)` equals `coordLaw`. -/
theorem coordLaw_ne_product (f g : Bool → ℝ) :
    ¬ ∀ a, coordLaw a = f (a true) * g (a false) := by
  intro h
  have hval (x y : Bool) : f x * g y = if x = y then 1 / 2 else 0 :=
    (h (prof x y)).symm.trans (coordLaw_apply x y)
  have h₁ := hval true true
  have h₂ := hval false false
  have h₃ := hval true false
  have h₄ := hval false true
  simp only [ite_true, Bool.true_eq_false, Bool.false_eq_true, ite_false] at h₁ h₂ h₃ h₄
  have hprod : (f true * g true) * (f false * g false) =
      (f true * g false) * (f false * g true) := by ring
  rw [h₁, h₂, h₃, h₄] at hprod
  norm_num at hprod

/-- Each player's recommendation under `coordLaw` is a fair coin. -/
theorem coordLaw_marginalD (i b : Bool) : coordLaw.marginalD i b = 1 / 2 := by
  have hsum (c : Bool → Bool) :
      ∑ x ∈ Finset.univ.filter (fun x : Bool → Bool ↦ x i = b),
        (FinDist.pure c : FinDist (Bool → Bool)) x = if c i = b then 1 else 0 := by
    simp [FinDist.pure_apply, Finset.sum_ite_eq, Finset.mem_filter]
  change ∑ x ∈ Finset.univ.filter (fun x : Bool → Bool ↦ x i = b),
      ((1 / 2 : ℝ) * (FinDist.pure (prof true true) : FinDist _) x +
        (1 - 1 / 2) * (FinDist.pure (prof false false) : FinDist _) x) = _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, hsum]
  cases i <;> cases b <;> simp [prof] <;> norm_num

/-- One state with an uninformative original signal. -/
def coordPi : Unit → FinDist (Bool → Unit) := fun _ ↦ FinDist.pure fun _ ↦ ()

/-- The rule recommends according to `coordLaw`. -/
def coordSigma : Unit → (Bool → Unit) → FinDist (Bool → Bool) := fun _ _ ↦ coordLaw

/-- Positive case: recommendations drawn jointly from `coordLaw` and followed induce it. -/
example : Induces coordPi coordSigma (recommendationExpansion coordPi coordSigma)
    followRecommendation :=
  induces_recommendationExpansion_followRecommendation _ _

/-- In the positive case the correlation lies in the extra signals, whose joint law is
`coordLaw`. -/
example (e : Bool → Bool) :
    (recommendationExpansion coordPi coordSigma).law () ((fun _ ↦ ()), e) = coordLaw e := by
  simp [coordPi, coordSigma]

/-- Counterexample: if the extra signals are independent across players, no behavioral profile
induces `coordLaw`, even with mixing. Conditionally independent randomization only produces
product laws. -/
theorem not_induces_coordLaw_of_independent_signals {E : Bool → Type} [∀ i, Fintype (E i)]
    (q : Expansion coordPi E) (ρ : ∀ i, E i → ℝ)
    (hq : ∀ e, q.law () ((fun _ ↦ ()), e) = ∏ i, ρ i (e i))
    (β : ∀ i, Unit → E i → FinDist Bool) :
    ¬ Induces coordPi coordSigma q β := by
  intro h
  have hfactor (a : Bool → Bool) :
      coordLaw a = ∏ i, ∑ ε : E i, ρ i ε * β i () ε (a i) := by
    have ha := h () (fun _ ↦ ()) a
    simp only [coordPi, coordSigma, FinDist.pure_apply, ite_true, one_mul] at ha
    rw [ha, Finset.prod_univ_sum]
    simp only [Fintype.piFinset_univ, hq, ← Finset.prod_mul_distrib]
  refine coordLaw_ne_product (fun x ↦ ∑ ε : E true, ρ true ε * β true () ε x)
    (fun y ↦ ∑ ε : E false, ρ false ε * β false () ε y) fun a ↦ ?_
  rw [hfactor, Fintype.prod_bool]

/-- Without extra information, mixed actions alone never induce `coordLaw`. -/
example (q : Expansion coordPi fun _ : Bool ↦ Unit) (β : ∀ _ : Bool, Unit → Unit → FinDist Bool) :
    ¬ Induces coordPi coordSigma q β := by
  refine not_induces_coordLaw_of_independent_signals q (fun _ _ ↦ 1) (fun e ↦ ?_) β
  have hsum := (q.law ()).sum_one
  rw [Fintype.sum_subsingleton _ ((fun _ ↦ ()), fun _ ↦ ())] at hsum
  rw [Subsingleton.elim e (fun _ ↦ ())]
  simpa using hsum

/-! ### Mixed behavior in matching pennies -/

section MatchingPennies

open MathEconLibExamples.GameTheory.MatchingPennies

/-- Uninformative original signals. -/
def mpPi : Unit → FinDist (Fin 2 → Unit) := fun _ ↦ FinDist.pure fun _ ↦ ()

/-- The independent uniform rule. -/
def mpSigma : Unit → (Fin 2 → Unit) → FinDist (Fin 2 → Fin 2) :=
  fun _ _ ↦ FinDist.productD fun _ ↦ uniformAction

/-- Uninformative extra signals. -/
def mpExpansion : Expansion mpPi fun _ : Fin 2 ↦ Unit where
  law _ := FinDist.pure ((fun _ ↦ ()), fun _ ↦ ())
  sum_law_eq _ t := by
    rw [Subsingleton.elim t (fun _ ↦ ())]
    simp [mpPi]

/-- Each player mixes uniformly. -/
def mpBehavior : ∀ _ : Fin 2, Unit → Unit → FinDist (Fin 2) := fun _ _ _ ↦ uniformAction

lemma sum_fin_two_profiles (f : (Fin 2 → Fin 2) → ℝ) :
    ∑ a, f a = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin 2)).symm f, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, finTwoArrowEquiv, add_assoc]

/-- Every action gives zero weighted interim payoff against a uniform opponent. -/
lemma mp_expandedInterimPayoff (i : Fin 2) (c : Fin 2) :
    expandedInterimPayoff (fun _ ↦ matchingPennies) FinDist.uniform mpExpansion mpBehavior
      i () () c = 0 := by
  simp only [expandedInterimPayoff, mpExpansion, mpBehavior, Fintype.sum_unique,
    Subsingleton.elim (fun _ : Fin 2 ↦ ()) default, and_self, ite_true]
  simp only [FinDist.pure_apply, ite_true, Fin.prod_univ_two, sum_fin_two_profiles]
  fin_cases i <;> fin_cases c <;> simp [Function.update]

/-- Uniform mixing with uninformative extra signals is an equilibrium of the expanded game. -/
theorem mp_isExpandedBNE :
    IsExpandedBNE (fun _ ↦ matchingPennies) FinDist.uniform mpExpansion mpBehavior := by
  intro i s ε r b _
  rw [mp_expandedInterimPayoff, mp_expandedInterimPayoff]

/-- The uniform behavior induces the independent uniform rule. -/
theorem mp_induces : Induces mpPi mpSigma mpExpansion mpBehavior := by
  intro ω t a
  rw [Fintype.sum_unique]
  simp [mpPi, mpSigma, mpExpansion, mpBehavior, FinDist.productD, Subsingleton.elim t default]
  rfl

/-- The reverse direction with genuinely mixed behavior: the independent uniform rule in matching
pennies is obedient. -/
example : IsObedient (fun _ ↦ matchingPennies) FinDist.uniform mpPi mpSigma :=
  isObedient_of_isExpandedBNE_of_induces _ _ _ _ mp_isExpandedBNE mp_induces

end MatchingPennies

/-! ### A profitable switch rules out implementation -/

/-- One player gets one from `true` and zero from `false`. -/
def switchGame : Unit → StrategicGame Unit (fun _ ↦ Bool) ℝ :=
  fun _ ↦ { payoff := fun _ a ↦ if a () then 1 else 0 }

/-- An uninformative original signal. -/
def switchPi : Unit → FinDist (Unit → Unit) := fun _ ↦ FinDist.pure fun _ ↦ ()

/-- Always recommend `false`. -/
def switchSigma : Unit → (Unit → Unit) → FinDist (Unit → Bool) :=
  fun _ _ ↦ FinDist.pure fun _ ↦ false

/-- Switching from `false` to `true` is profitable, so the rule is not obedient. -/
theorem switch_not_obedient :
    ¬ IsObedient switchGame (FinDist.pure ()) switchPi switchSigma := by
  intro h
  have := h () () false true
  rw [obedienceSlack_eq_expect] at this
  simp [switchGame, switchPi, switchSigma, FinDist.expect_pure] at this
  norm_num at this

/-- No equilibrium of any finite expansion induces the rule. -/
example : ¬ ∃ (E : Unit → Type) (_ : ∀ i, Fintype (E i)) (q : Expansion switchPi E)
    (β : ∀ i, Unit → E i → FinDist Bool),
    IsExpandedBNE switchGame (FinDist.pure ()) q β ∧ Induces switchPi switchSigma q β :=
  fun h ↦ switch_not_obedient
    ((isObedient_iff_exists_isExpandedBNE_induces _ _ _ _).mpr h)

/-! ### A null original signal profile -/

/-- The original signal is always `false`, so the profile sending `true` is null. -/
def nullPi : Unit → FinDist (Unit → Bool) := fun _ ↦ FinDist.pure fun _ ↦ false

/-- Recommend `false` on the realized signal and `true` on the null one. -/
def nullSigma : Unit → (Unit → Bool) → FinDist (Unit → Bool) :=
  fun _ t ↦ FinDist.pure fun _ ↦ t ()

/-- Recommend `false` on every signal. -/
def nullSigma' : Unit → (Unit → Bool) → FinDist (Unit → Bool) :=
  fun _ _ ↦ FinDist.pure fun _ ↦ false

/-- The rules differ on the null signal profile. -/
example : nullSigma () (fun _ ↦ true) ≠ nullSigma' () (fun _ ↦ true) := by
  intro h
  have := congrArg (fun d : FinDist (Unit → Bool) ↦ d fun _ ↦ true) h
  simp [nullSigma, nullSigma', funext_iff] at this

/-- The pair inducing one rule also induces the other: the null row is unconstrained. -/
example : Induces nullPi nullSigma' (recommendationExpansion nullPi nullSigma)
    followRecommendation := by
  intro ω t a
  rw [← induces_recommendationExpansion_followRecommendation nullPi nullSigma ω t a]
  by_cases ht : t = fun _ ↦ false
  · subst ht
    rfl
  · have h0 : nullPi ω t = 0 := by
      simp only [nullPi, FinDist.pure_apply, ite_eq_right_iff, one_ne_zero, imp_false]
      exact Ne.symm ht
    rw [h0, zero_mul, zero_mul]

/-! ### A zero-prior state with positive original-signal mass -/

/-- State `true` has zero prior probability. -/
def zeroPrior : FinDist Bool := FinDist.pure false

/-- The original signal is uninformative, so each state gives it mass one. -/
def zeroPi : Bool → FinDist (Bool → Unit) := fun _ ↦ FinDist.pure fun _ ↦ ()

/-- The baseline rule recommends according to `coordLaw` in both states. -/
def zeroSigma : Bool → (Bool → Unit) → FinDist (Bool → Bool) := fun _ _ ↦ coordLaw

/-- The modified rule recommends `false` to both players in state `true`. -/
def zeroSigma' : Bool → (Bool → Unit) → FinDist (Bool → Bool) :=
  fun ω _ ↦ if ω then FinDist.pure (prof false false) else coordLaw

/-- State `true` has zero prior and positive original-signal mass. -/
example (t : Bool → Unit) : zeroPrior true = 0 ∧ 0 < zeroPi true t := by
  have ht : (fun _ : Bool ↦ ()) = t := Subsingleton.elim _ _
  simp [zeroPrior, zeroPi, ht]

/-- The two rules have the same ex-ante law of state, original signal and recommendation. -/
example : exAnteLaw zeroPrior zeroPi zeroSigma = exAnteLaw zeroPrior zeroPi zeroSigma' := by
  ext ⟨ω, t, a⟩
  simp only [exAnteLaw_apply]
  cases ω
  · simp [zeroSigma, zeroSigma']
  · simp [zeroPrior]

/-- The two rules have different statewise laws at the zero-prior state. -/
lemma statewise_ne_at_zero_prior :
    zeroPi true (fun _ ↦ ()) * zeroSigma true (fun _ ↦ ()) (prof true true) ≠
      zeroPi true (fun _ ↦ ()) * zeroSigma' true (fun _ ↦ ()) (prof true true) := by
  have hne : prof false false ≠ prof true true := fun h ↦ by simpa [prof] using congrFun h true
  simp [zeroPi, zeroSigma, zeroSigma', coordLaw_apply, FinDist.pure_apply, hne]

/-- No expansion and behavioral profile induce both rules. -/
example {E : Bool → Type} [∀ i, Fintype (E i)] (q : Expansion zeroPi E)
    (β : ∀ i, Unit → E i → FinDist Bool) (h : Induces zeroPi zeroSigma q β) :
    ¬ Induces zeroPi zeroSigma' q β := fun h' ↦
  statewise_ne_at_zero_prior <|
    (h true (fun _ ↦ ()) (prof true true)).trans (h' true (fun _ ↦ ()) (prof true true)).symm

end MathEconLibTest.GameTheory.BayesCorrelatedExpansion
