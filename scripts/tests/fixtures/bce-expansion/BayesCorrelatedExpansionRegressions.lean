/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.Probability.FinDist.Simplex

/-!
# Regression fixtures for finite information expansions

These fixtures pin down the statewise induction identity proposed in issue #562 for finite Bayes
correlated equilibrium, before an expansion API exists. For a state `ω`, an original signal profile
`t` and an action profile `a`, an expansion `q` and behavioral rows `β` induce the rule `σ` when

```text
π ω t * σ ω t a = ∑ e, q ω (t, e) * ∏ i, β i (t i) (e i) (a i).
```

The predicate `Induces` below restates this identity for the fixtures only. It is local to the
test file and is not a proposed public API.

The first fixture shows that the identity distinguishes correlated extra signals from independent
behavioral randomization. Two players coordinate on a common fair coin. The recommendation law
`coordLaw` has uniform marginals, but the product of these marginals differs from it. Drawing
recommendations jointly as extra signals and obeying them induces `coordLaw`. If the extra
signals are independent across players, no behavioral profile induces `coordLaw`, even with
mixing, since conditionally independent randomization only produces product laws.

The second fixture concerns a state with zero prior and positive original-signal mass. Changing
the rule there leaves the ex-ante law unchanged, but it changes the statewise law, so no expansion
induces both rules.

This standalone fixture lies outside the library source trees, so it is neither imported by
`MathEconLibTest` nor built by `lake build`. From the repository root, check it with

```text
lake build MathEconLib.Probability.FinDist.Simplex
lake env lean scripts/tests/fixtures/bce-expansion/BayesCorrelatedExpansionRegressions.lean
```

## Main statements

* `coordLaw_marginalD`, `coordLaw_ne_productD_marginals`: equal marginals, different joint law.
* `induces_recommendationExpansion_obey`: recommendations as extra signals induce any rule.
* `coordLaw_induced_by_correlated_signals`: the positive case for `coordLaw`.
* `not_induces_coordLaw_of_independent_signals`: the counterexample with independent signals.
* `exAnte_eq_of_zero_prior`, `statewise_ne_at_zero_prior`, `not_induces_both_at_zero_prior`:
  the zero-prior fixture.

## References

* D. Bergemann and S. Morris (2016), *Bayes correlated equilibrium and the comparison of
  information structures in games*, Theoretical Economics **11**, 487–522, Theorem 1.

## Tags

bayes correlated equilibrium, information expansion, correlation, regression test
-/

@[expose] public noncomputable section

open MathEconLib.Probability
open BigOperators

namespace MathEconLibTest.BayesCorrelatedExpansionRegressions

/-! ### The statewise induction identity -/

section Induces

variable {I Ω : Type*} {T A E : I → Type*}
  [Fintype I] [DecidableEq I] [∀ i, Fintype (T i)] [∀ i, Fintype (A i)]
  [∀ i, Fintype (E i)]

/-- The statewise induction identity of issue #562, restated locally for these fixtures. The
expansion `q ω` is a joint law of original and extra signal profiles in state `ω`, and `β i s ε`
is player `i`'s mixed action after original signal `s` and extra signal `ε`. -/
def Induces (π : Ω → FinDist (∀ j, T j)) (σ : Ω → (∀ j, T j) → FinDist (∀ j, A j))
    (q : Ω → FinDist ((∀ j, T j) × ∀ j, E j)) (β : ∀ i, T i → E i → FinDist (A i)) : Prop :=
  ∀ ω t a, π ω t * σ ω t a = ∑ e, q ω (t, e) * ∏ i, β i (t i) (e i) (a i)

/-- The original-signal marginal of the expansion is `π` in every state. -/
def HasOriginalMarginal (π : Ω → FinDist (∀ j, T j))
    (q : Ω → FinDist ((∀ j, T j) × ∀ j, E j)) : Prop :=
  ∀ ω t, ∑ e, q ω (t, e) = π ω t

end Induces

/-! ### Recommendations as extra signals -/

section Recommendation

variable {I Ω : Type*} {T A : I → Type*}
  [Fintype I] [DecidableEq I] [∀ i, Fintype (T i)] [∀ i, Fintype (A i)]

/-- Total mass of a finite distribution, written with coercions. -/
lemma sum_coe {α : Type*} [Fintype α] (d : FinDist α) : ∑ a, d a = 1 := d.sum_one

/-- The forward witness of issue #562: each state draws an original signal profile from `π` and
then a recommendation profile from `σ`, which serves as the extra signal profile. -/
noncomputable def recommendationExpansion (π : Ω → FinDist (∀ j, T j))
    (σ : Ω → (∀ j, T j) → FinDist (∀ j, A j)) (ω : Ω) :
    FinDist ((∀ j, T j) × ∀ j, A j) :=
  ⟨fun x ↦ π ω x.1 * σ ω x.1 x.2,
    fun x ↦ mul_nonneg ((π ω).nonneg x.1) ((σ ω x.1).nonneg x.2), by
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, sum_coe, mul_one]⟩

/-- Each player plays the recommended action with probability one. -/
noncomputable def obey [∀ i, DecidableEq (A i)] (i : I) (_ : T i) (r : A i) : FinDist (A i) :=
  FinDist.pure r

/-- The recommendation expansion has original-signal marginal `π`. -/
theorem hasOriginalMarginal_recommendationExpansion (π : Ω → FinDist (∀ j, T j))
    (σ : Ω → (∀ j, T j) → FinDist (∀ j, A j)) :
    HasOriginalMarginal π (recommendationExpansion π σ) := by
  intro ω t
  change ∑ e, π ω t * σ ω t e = π ω t
  rw [← Finset.mul_sum, sum_coe, mul_one]

/-- Drawing recommendations as extra signals and obeying them induces the rule statewise. -/
theorem induces_recommendationExpansion_obey [∀ i, DecidableEq (A i)] (π : Ω → FinDist (∀ j, T j))
    (σ : Ω → (∀ j, T j) → FinDist (∀ j, A j)) :
    Induces π σ (recommendationExpansion π σ) obey := by
  classical
  intro ω t a
  change π ω t * σ ω t a =
    ∑ e, π ω t * σ ω t e * ∏ i, (FinDist.pure (e i) : FinDist (A i)) (a i)
  have hprod (e : ∀ j, A j) :
      ∏ i, (FinDist.pure (e i) : FinDist (A i)) (a i) = if e = a then 1 else 0 := by
    simp only [FinDist.pure_apply]
    rw [Finset.prod_boole]
    simp [funext_iff]
  simp_rw [hprod, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

end Recommendation

/-! ### Correlated recommendations for two players -/

/-- The action profile in which player `true` plays `x` and player `false` plays `y`. -/
def prof (x y : Bool) : Bool → Bool := fun i ↦ cond i x y

/-- Every action profile of the two players is some `prof x y`. -/
lemma prof_eta (a : Bool → Bool) : prof (a true) (a false) = a := by
  funext i
  cases i <;> rfl

/-- Probability one half. -/
def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Both players play `true`, or both play `false`, each with probability one half. -/
noncomputable def coordLaw : FinDist (Bool → Bool) :=
  FinDist.mixture half (FinDist.pure (prof true true)) (FinDist.pure (prof false false))

/-- Mass of `coordLaw` at each action profile. -/
lemma coordLaw_apply (x y : Bool) : coordLaw (prof x y) = if x = y then 1 / 2 else 0 := by
  have hinj : ∀ {x y x' y'}, prof x y = prof x' y' ↔ x = x' ∧ y = y' := by
    intro x y x' y'
    refine ⟨fun h ↦ ⟨congrFun h true, congrFun h false⟩, fun h ↦ by rw [h.1, h.2]⟩
  change (1 / 2 : ℝ) * (FinDist.pure (prof true true) : FinDist _) (prof x y) +
    (1 - 1 / 2) * (FinDist.pure (prof false false) : FinDist _) (prof x y) = _
  simp only [FinDist.pure_apply, hinj]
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

/-- The law of independent recommendations with the same marginals as `coordLaw`. -/
noncomputable def independentLaw : FinDist (Bool → Bool) :=
  FinDist.productD fun i ↦
    (⟨coordLaw.marginalD i, coordLaw.marginalD_nonneg i, coordLaw.marginalD_sum_one i⟩ :
      FinDist Bool)

/-- Independent recommendations have the same marginals as `coordLaw`. -/
theorem independentLaw_marginalD (i b : Bool) : independentLaw.marginalD i b = 1 / 2 := by
  have hsum := independentLaw.marginalD_sum_one i
  -- Each profile has mass one quarter, so each coordinate fiber of two profiles has mass one half.
  have hmass (a : Bool → Bool) : independentLaw a = 1 / 4 := by
    change ∏ j : Bool, coordLaw.marginalD j (a j) = 1 / 4
    rw [Fintype.prod_bool, coordLaw_marginalD, coordLaw_marginalD]
    norm_num
  unfold FinDist.marginalD
  simp only [hmass, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun x : Bool → Bool ↦ x i = b).card = 2 := by
    cases i <;> cases b <;> decide
  rw [hcard]
  norm_num

/-- Independent draws from the marginals of `coordLaw` give a different joint law. -/
theorem coordLaw_ne_productD_marginals : coordLaw ≠ independentLaw := by
  intro h
  refine coordLaw_ne_product (coordLaw.marginalD true) (coordLaw.marginalD false) fun a ↦ ?_
  calc coordLaw a = independentLaw a := by rw [h]
    _ = ∏ j : Bool, coordLaw.marginalD j (a j) := rfl
    _ = _ := Fintype.prod_bool _

/-! ### Positive case: correlated extra signals -/

/-- One state with an uninformative original signal and recommendation law `coordLaw`. -/
noncomputable def coordPi : Unit → FinDist (Bool → Unit) := fun _ ↦ FinDist.pure fun _ ↦ ()

/-- The rule recommends according to `coordLaw`. -/
noncomputable def coordSigma : Unit → (Bool → Unit) → FinDist (Bool → Bool) := fun _ _ ↦ coordLaw

/-- Positive case: when recommendations are drawn jointly from `coordLaw` and given as extra
signals, deterministic obedience induces `coordLaw` statewise. -/
theorem coordLaw_induced_by_correlated_signals :
    HasOriginalMarginal coordPi (recommendationExpansion coordPi coordSigma) ∧
      Induces coordPi coordSigma (recommendationExpansion coordPi coordSigma) obey :=
  ⟨hasOriginalMarginal_recommendationExpansion _ _,
    induces_recommendationExpansion_obey _ _⟩

/-- The correlation in the positive case lies in the extra signals: their joint law in the
expansion is `coordLaw`, which is not a product law. -/
theorem recommendationExpansion_signals_correlated (e : Bool → Bool) :
    recommendationExpansion coordPi coordSigma () ((fun _ ↦ ()), e) = coordLaw e := by
  change (FinDist.pure (fun _ : Bool ↦ ()) : FinDist (Bool → Unit)) (fun _ ↦ ()) * coordLaw e = _
  simp

/-! ### Counterexample: independent extra signals -/

/-- Counterexample: if the extra signals are drawn independently across players, then no
behavioral profile induces `coordLaw`, even with mixed behavior. Conditionally independent
randomization cannot create correlation. Taking each `E i` to be `Unit` covers expansions
without extra information. -/
theorem not_induces_coordLaw_of_independent_signals {E : Bool → Type*} [∀ i, Fintype (E i)]
    (q : Unit → FinDist ((Bool → Unit) × ∀ j, E j)) (ρ : ∀ i, E i → ℝ)
    (hq : ∀ e, q () ((fun _ ↦ ()), e) = ∏ i, ρ i (e i))
    (β : ∀ i, Unit → E i → FinDist Bool) :
    ¬ Induces coordPi coordSigma q β := by
  intro h
  -- The induced law factors into one behavioral mixture for each player.
  have hfactor (a : Bool → Bool) :
      coordLaw a = ∏ i, ∑ ε : E i, ρ i ε * β i () ε (a i) := by
    have ha := h () (fun _ ↦ ()) a
    change (FinDist.pure (fun _ : Bool ↦ ()) : FinDist (Bool → Unit)) (fun _ ↦ ()) * coordLaw a =
      _ at ha
    rw [FinDist.pure_apply, ite_eq_left rfl, one_mul] at ha
    rw [ha, Finset.prod_univ_sum]
    simp only [Fintype.piFinset_univ, hq, ← Finset.prod_mul_distrib]
  refine coordLaw_ne_product (fun x ↦ ∑ ε : E true, ρ true ε * β true () ε x)
    (fun y ↦ ∑ ε : E false, ρ false ε * β false () ε y) fun a ↦ ?_
  rw [hfactor, Fintype.prod_bool]

/-- Special case without extra information: a profile of mixed actions never induces
`coordLaw`. -/
theorem not_induces_coordLaw_without_extra_signals
    (q : Unit → FinDist ((Bool → Unit) × (Bool → Unit)))
    (β : ∀ _ : Bool, Unit → Unit → FinDist Bool) :
    ¬ Induces coordPi coordSigma q β := by
  refine not_induces_coordLaw_of_independent_signals (E := fun _ ↦ Unit) q (fun _ _ ↦ 1)
    (fun e ↦ ?_) β
  have hsub : ∀ x : (Bool → Unit) × (Bool → Unit), x = ((fun _ ↦ ()), fun _ ↦ ()) :=
    fun _ ↦ Subsingleton.elim _ _
  have hsum := (q ()).sum_one
  rw [Fintype.sum_subsingleton _ ((fun _ ↦ ()), fun _ ↦ ())] at hsum
  rw [Subsingleton.elim e (fun _ ↦ ())]
  simpa using hsum

/-! ### A zero-prior state with positive original-signal mass -/

/-- State `true` has zero prior probability. -/
noncomputable def zeroPrior : FinDist Bool := FinDist.pure false

/-- The original signal is uninformative, so each state gives it mass one. -/
noncomputable def zeroPi : Bool → FinDist (Bool → Unit) := fun _ ↦ FinDist.pure fun _ ↦ ()

/-- The baseline rule recommends according to `coordLaw` in both states. -/
noncomputable def zeroSigma : Bool → (Bool → Unit) → FinDist (Bool → Bool) := fun _ _ ↦ coordLaw

/-- The modified rule recommends `false` to both players in state `true`. -/
noncomputable def zeroSigma' : Bool → (Bool → Unit) → FinDist (Bool → Bool) :=
  fun ω _ ↦ if ω then FinDist.pure (prof false false) else coordLaw

/-- State `true` has zero prior and positive original-signal mass. -/
theorem zeroPrior_true_and_zeroPi_pos (t : Bool → Unit) :
    zeroPrior true = 0 ∧ 0 < zeroPi true t := by
  have ht : (fun _ : Bool ↦ ()) = t := Subsingleton.elim _ _
  simp [zeroPrior, zeroPi, ht]

/-- The two rules have the same ex-ante law of state, original signal and recommendation. -/
theorem exAnte_eq_of_zero_prior (ω : Bool) (t : Bool → Unit) (a : Bool → Bool) :
    zeroPrior ω * zeroPi ω t * zeroSigma ω t a = zeroPrior ω * zeroPi ω t * zeroSigma' ω t a := by
  cases ω
  · simp [zeroSigma, zeroSigma']
  · simp [zeroPrior]

/-- The two rules have different statewise laws at the zero-prior state. -/
theorem statewise_ne_at_zero_prior :
    zeroPi true (fun _ ↦ ()) * zeroSigma true (fun _ ↦ ()) (prof true true) ≠
      zeroPi true (fun _ ↦ ()) * zeroSigma' true (fun _ ↦ ()) (prof true true) := by
  have hne : prof false false ≠ prof true true := fun h ↦ by simpa [prof] using congrFun h true
  simp [zeroPi, zeroSigma, zeroSigma', coordLaw_apply, FinDist.pure_apply, hne]

/-- No expansion and behavioral profile induce both rules, even though the rules have the same
ex-ante law. -/
theorem not_induces_both_at_zero_prior {E : Bool → Type*} [∀ i, Fintype (E i)]
    (q : Bool → FinDist ((Bool → Unit) × ∀ j, E j)) (β : ∀ i, Unit → E i → FinDist Bool)
    (h : Induces zeroPi zeroSigma q β) : ¬ Induces zeroPi zeroSigma' q β := by
  intro h'
  exact statewise_ne_at_zero_prior <|
    (h true (fun _ ↦ ()) (prof true true)).trans (h' true (fun _ ↦ ()) (prof true true)).symm

end MathEconLibTest.BayesCorrelatedExpansionRegressions
