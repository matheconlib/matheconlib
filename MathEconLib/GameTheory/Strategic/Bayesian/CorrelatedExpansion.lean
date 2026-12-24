/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import MathEconLib.GameTheory.Strategic.Bayesian.Correlated

/-!
# Finite Bayes correlated equilibrium via information expansions

Fix a state-indexed finite game `G`, a prior `ψ` on states, an original signal kernel `π` and a
decision rule `σ`. An information expansion gives each player `i` an extra private signal in
`E i`. In each state `ω` it draws the original and extra signal profiles jointly from
`q.law ω`, whose original-signal marginal is `π ω`. A behavioral profile `β` lets player `i`
mix over actions according to their own pair of original and extra signals. Players randomize
independently given the full signal profile, but the expansion may correlate signals arbitrarily.

The pair `(q, β)` induces `σ` when, in every state, the joint law of the original signal profile
and the action profile agrees with the one given by `π` and `σ`:

```text
π ω t * σ ω t a = ∑ e, q ω (t, e) * ∏ i, β i (t i) (e i) (a i).
```

The identity is imposed in every state, including states with zero prior probability, and on
every original signal profile. On null signal profiles both sides vanish, so it does not
constrain the normalized row `σ ω t` there.

A behavioral profile is a Bayes–Nash equilibrium of the expanded game when each action in the
support of a player's row at a signal pair is a best response. The comparison uses payoffs
weighted by the prior and expansion probabilities, so null signal pairs impose no constraint.

## Main definitions

* `BayesCorrelated.Expansion`: extra signals jointly distributed with the original signals.
* `BayesCorrelated.Induces`: the statewise induction identity.
* `BayesCorrelated.expandedInterimPayoff`: weighted interim payoff in the expanded game.
* `BayesCorrelated.IsExpandedBNE`: Bayes–Nash equilibrium of the expanded game.
* `BayesCorrelated.recommendationExpansion`, `BayesCorrelated.followRecommendation`: the
  recommended actions as extra signals, and obeying them.

## Main statements

* `BayesCorrelated.obedienceSlack_eq_sum_mul_sub`: under induction, each obedience slack is a
  sum of expanded best-response gaps, weighted by the probability of the recommended action.
* `BayesCorrelated.isObedient_of_isExpandedBNE_of_induces`: an equilibrium of any finite
  expansion induces an obedient rule.
* `BayesCorrelated.isExpandedBNE_followRecommendation_iff`,
  `BayesCorrelated.induces_recommendationExpansion_followRecommendation`: following the
  recommendations is an equilibrium of the recommendation expansion exactly when the rule is
  obedient, and it induces the rule.
* `BayesCorrelated.isObedient_iff_exists_isExpandedBNE_induces`: a decision rule is obedient
  exactly when some finite expansion has a Bayes–Nash equilibrium that induces it.

## References

Dirk Bergemann and Stephen Morris (2016), *Bayes correlated equilibrium and the comparison of
information structures in games*, Theoretical Economics **11**, 487–522, Theorem 1.
[DOI](https://doi.org/10.3982/TE1808). Bergemann and Morris assume a full-support prior and
state the induction condition after weighting by the prior. Here the prior may vanish on some
states and induction is required state by state.

The finite standalone development by Arthur Freitas Ramos, David Barros Hulak and
Ruy Jose Guerra Barretto de Queiroz is registered as
[Palomar v1](https://data.palomar-registry.org/entries/PALOMAR-2026-10-02-000007-v1.json).

## Tags

bayes correlated equilibrium, information expansion, bayes nash equilibrium, obedience
-/

@[expose] public noncomputable section

namespace MathEconLib.GameTheory.BayesCorrelated

open MathEconLib.Probability
open BigOperators

universe uI uΩ uT uA uE

section Expansion

variable {I : Type uI} {Ω : Type uΩ} {T : I → Type uT} {A : I → Type uA} {E : I → Type uE}
  [Fintype I] [DecidableEq I] [Fintype Ω]
  [∀ i, Fintype (T i)] [∀ i, Fintype (A i)] [∀ i, Fintype (E i)]

/-- An information expansion of the original signal kernel `π` by the extra signals `E i`. In
each state, `law ω` is the joint law of the original and extra signal profiles, and its
original-signal marginal is `π ω`. -/
structure Expansion (π : Ω → FinDist (∀ j, T j)) (E : I → Type uE) [∀ i, Fintype (E i)] where
  /-- Joint law of the original and extra signal profiles in each state. -/
  law : Ω → FinDist ((∀ j, T j) × ∀ j, E j)
  /-- The original-signal marginal is `π` in every state. -/
  sum_law_eq : ∀ ω t, ∑ e, law ω (t, e) = π ω t

/-- The expansion `q` and behavioral profile `β` induce the rule `σ` when, in every state, the
joint law of the original signal profile and the action profile is the one given by `π` and
`σ`. Here `β i s ε` is player `i`'s mixed action after original signal `s` and extra signal
`ε`. -/
def Induces (π : Ω → FinDist (∀ j, T j)) (σ : Ω → (∀ j, T j) → FinDist (∀ j, A j))
    (q : Expansion π E) (β : ∀ i, T i → E i → FinDist (A i)) : Prop :=
  ∀ ω t a, π ω t * σ ω t a = ∑ e, q.law ω (t, e) * ∏ i, β i (t i) (e i) (a i)

variable (G : Ω → StrategicGame I A ℝ) (ψ : FinDist Ω) {π : Ω → FinDist (∀ j, T j)}
  (q : Expansion π E) (β : ∀ i, T i → E i → FinDist (A i))

/-- Weighted interim payoff to player `i` at the signal pair `(s, ε)` from playing `c` in the
expanded game. All actions are drawn from `β` and player `i`'s own draw is then replaced by `c`.
The weight is the joint probability of the state and the signal profiles. -/
def expandedInterimPayoff (i : I) (s : T i) (ε : E i) (c : A i) : ℝ := by
  classical
  exact ∑ ω, ∑ t, ∑ e, ∑ a, if t i = s ∧ e i = ε then
    ψ ω * q.law ω (t, e) * (∏ j, β j (t j) (e j) (a j)) * (G ω).payoff i (Function.update a i c)
  else 0

/-- Bayes–Nash equilibrium of the expanded game: at each signal pair, every action played with
positive probability has a weighted interim payoff at least that of any other action. -/
def IsExpandedBNE : Prop :=
  ∀ i s ε r b, 0 < β i s ε r →
    expandedInterimPayoff G ψ q β i s ε b ≤ expandedInterimPayoff G ψ q β i s ε r

omit [Fintype I] [∀ i, Fintype (A i)] in
/-- Replacing a coordinate and then replacing it again keeps only the second replacement. -/
private lemma update_update_self (a : ∀ j, A j) (i : I) (x y : A i) :
    Function.update (Function.update a i x) i y = Function.update a i y :=
  Function.update_idem _ _ _

/-- Sums over action profiles with coordinate `i` fixed to `x` do not depend on `x` when the
summand ignores coordinate `i`. -/
private lemma sum_ite_coord_eq [∀ i, DecidableEq (A i)] (i : I) (h : (∀ j, A j) → ℝ)
    (hh : ∀ a x, h (Function.update a i x) = h a) (x y : A i) :
    (∑ a, if a i = x then h a else 0) = ∑ a, if a i = y then h a else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun a ↦ Function.update a i y) (fun a ↦ Function.update a i x)
    ?_ ?_ ?_ ?_ ?_ <;> intro a ha <;> simp_all

/-- Fixing coordinate `i` of an independent draw at `r` scales a summand that ignores coordinate
`i` by the probability of `r`. -/
private lemma sum_ite_mul_prod [∀ i, DecidableEq (A i)] (w : ∀ j, FinDist (A j)) (i : I) (r : A i)
    (g : (∀ j, A j) → ℝ) (hg : ∀ a x, g (Function.update a i x) = g a) :
    (∑ a, if a i = r then (∏ j, w j (a j)) * g a else 0) =
      w i r * ∑ a, (∏ j, w j (a j)) * g a := by
  set h : (∀ j, A j) → ℝ := fun a ↦ (∏ j ∈ Finset.univ.erase i, w j (a j)) * g a with hdef
  have hh : ∀ a x, h (Function.update a i x) = h a := by
    intro a x
    simp only [hdef, hg]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hsplit (a : ∀ j, A j) : (∏ j, w j (a j)) * g a = w i (a i) * h a := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ w j (a j)) (Finset.mem_univ i), hdef,
      mul_assoc]
  simp_rw [hsplit]
  have hlhs : (∑ a, if a i = r then w i (a i) * h a else 0) =
      w i r * ∑ a, if a i = r then h a else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with ha
    · rw [ha]
    · rw [mul_zero]
  have hrhs : (∑ a, w i (a i) * h a) = ∑ a, if a i = r then h a else 0 := by
    calc (∑ a, w i (a i) * h a)
        = ∑ a, ∑ x, w i x * if a i = x then h a else 0 := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp [mul_ite, Finset.sum_ite_eq]
      _ = ∑ x, w i x * ∑ a, if a i = x then h a else 0 := by
          rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum]
      _ = ∑ x, w i x * ∑ a, if a i = r then h a else 0 := by
          simp_rw [sum_ite_coord_eq i h hh _ r]
      _ = _ := by
          rw [← Finset.sum_mul]
          simp [show ∑ x, w i x = 1 from (w i).sum_one]
  rw [hlhs, hrhs]

/-- Under induction, the obedience slack of switching from `r` to `b` at original signal `s` is
the sum over extra signals `ε` of the probability that the row at `(s, ε)` plays `r`, times the
gain in weighted interim payoff from `r` over `b` at that signal pair. -/
theorem obedienceSlack_eq_sum_mul_sub {σ : Ω → (∀ j, T j) → FinDist (∀ j, A j)}
    (hind : Induces π σ q β) (i : I) (s : T i) (r b : A i) :
    obedienceSlack G ψ π σ i s r b = ∑ ε, β i s ε r *
      (expandedInterimPayoff G ψ q β i s ε r - expandedInterimPayoff G ψ q β i s ε b) := by
  classical
  -- `D ω a` is the gain from `r` over `b` with player `i`'s own action overwritten.
  set D : Ω → (∀ j, A j) → ℝ := fun ω a ↦
    (G ω).payoff i (Function.update a i r) - (G ω).payoff i (Function.update a i b) with hD
  have hDinv (ω : Ω) (a : ∀ j, A j) (x : A i) : D ω (Function.update a i x) = D ω a := by
    simp only [hD, update_update_self]
  have hlhs : obedienceSlack G ψ π σ i s r b = ∑ ω, ∑ t, ∑ a,
      ψ ω * (π ω t * σ ω t a) * (if t i = s ∧ a i = r then D ω a else 0) := by
    rw [obedienceSlack_eq_expect]
    simp only [FinDist.expect_eq_sum, smul_eq_mul, FinDist.pmf_eq_coe, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun t _ ↦
      Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : t i = s ∧ a i = r
    · have hu : Function.update a i r = a := by rw [← h.2, Function.update_eq_self]
      simp only [h, and_self, ite_true, hD, hu]
      ring
    · simp [h]
  have hmid : obedienceSlack G ψ π σ i s r b = ∑ ω, ∑ t, ∑ e, if t i = s then
      β i s (e i) r * ∑ a, ψ ω * q.law ω (t, e) * (∏ j, β j (t j) (e j) (a j)) * D ω a
      else 0 := by
    rw [hlhs]
    refine Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    calc ∑ a, ψ ω * (π ω t * σ ω t a) * (if t i = s ∧ a i = r then D ω a else 0)
        = ∑ a, ∑ e, ψ ω * q.law ω (t, e) * (∏ j, β j (t j) (e j) (a j)) *
            (if t i = s ∧ a i = r then D ω a else 0) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [hind ω t a, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          ring
      _ = ∑ e, ∑ a, ψ ω * q.law ω (t, e) * (∏ j, β j (t j) (e j) (a j)) *
            (if t i = s ∧ a i = r then D ω a else 0) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          by_cases ht : t i = s
          · subst ht
            have key := sum_ite_mul_prod (fun j ↦ β j (t j) (e j)) i r
              (fun a ↦ ψ ω * q.law ω (t, e) * D ω a) fun a x ↦ by simp only [hDinv]
            simp only [true_and, ite_true]
            calc _ = ∑ a, if a i = r then
                    (∏ j, β j (t j) (e j) (a j)) * (ψ ω * q.law ω (t, e) * D ω a) else 0 := by
                  refine Finset.sum_congr rfl fun a _ ↦ ?_
                  by_cases ha : a i = r <;> simp [ha, mul_comm, mul_left_comm]
              _ = _ := by
                  rw [key, Finset.mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a _ ↦ ?_
                  ring
          · simp [ht]
  have hdiff (ε : E i) : expandedInterimPayoff G ψ q β i s ε r -
      expandedInterimPayoff G ψ q β i s ε b = ∑ ω, ∑ t, ∑ e, if t i = s ∧ e i = ε then
        ∑ a, ψ ω * q.law ω (t, e) * (∏ j, β j (t j) (e j) (a j)) * D ω a else 0 := by
    unfold expandedInterimPayoff
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs
    · rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hD]
      ring
    · simp
  rw [hmid]
  simp_rw [hdiff, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases ht : t i = s
  · simp [ht, mul_ite, Finset.sum_ite_eq, Finset.mul_sum]
  · simp [ht]

/-- An equilibrium of a finite expansion that induces a decision rule makes the rule obedient.
The prior and the original signal masses may vanish. -/
theorem isObedient_of_isExpandedBNE_of_induces {σ : Ω → (∀ j, T j) → FinDist (∀ j, A j)}
    (hβ : IsExpandedBNE G ψ q β) (hind : Induces π σ q β) : IsObedient G ψ π σ := by
  intro i s r b
  rw [obedienceSlack_eq_sum_mul_sub G ψ q β hind]
  refine Finset.sum_nonneg fun ε _ ↦ ?_
  rcases ((β i s ε).nonneg r).eq_or_lt with h | h
  · rw [FinDist.pmf_eq_coe] at h
    rw [← h, zero_mul]
  · exact mul_nonneg h.le (sub_nonneg.mpr (hβ i s ε r b h))

end Expansion

section Recommendation

variable {I : Type uI} {Ω : Type uΩ} {T : I → Type uT} {A : I → Type uA}
  [Fintype I] [DecidableEq I] [∀ i, Fintype (T i)] [∀ i, Fintype (A i)]

/-- The recommendation expansion: in state `ω`, draw the original signal profile from `π ω` and
then the recommended action profile from `σ ω t`, and give each player their recommendation as
the extra signal. -/
def recommendationExpansion (π : Ω → FinDist (∀ j, T j))
    (σ : Ω → (∀ j, T j) → FinDist (∀ j, A j)) : Expansion π A where
  law ω := ⟨fun x ↦ π ω x.1 * σ ω x.1 x.2,
    fun x ↦ mul_nonneg ((π ω).nonneg x.1) ((σ ω x.1).nonneg x.2), by
      simp only [Fintype.sum_prod_type, ← Finset.mul_sum]
      simp⟩
  sum_law_eq ω t := by
    change ∑ e, π ω t * σ ω t e = π ω t
    rw [← Finset.mul_sum]
    simp

/-- Mass of the recommendation expansion at an original signal profile and a recommendation
profile. -/
@[simp] theorem recommendationExpansion_law_apply (π : Ω → FinDist (∀ j, T j))
    (σ : Ω → (∀ j, T j) → FinDist (∀ j, A j)) (ω : Ω) (t : ∀ j, T j) (e : ∀ j, A j) :
    (recommendationExpansion π σ).law ω (t, e) = π ω t * σ ω t e := rfl

/-- Each player plays their recommended action with probability one. -/
def followRecommendation [∀ i, DecidableEq (A i)] (i : I) (_ : T i) (r : A i) : FinDist (A i) :=
  FinDist.pure r

/-- Following the recommendations of the recommendation expansion induces the rule in every
state. -/
theorem induces_recommendationExpansion_followRecommendation [∀ i, DecidableEq (A i)]
    (π : Ω → FinDist (∀ j, T j)) (σ : Ω → (∀ j, T j) → FinDist (∀ j, A j)) :
    Induces π σ (recommendationExpansion π σ) followRecommendation := by
  intro ω t a
  have hprod (e : ∀ j, A j) :
      ∏ i, followRecommendation i (t i) (e i) (a i) = if e = a then 1 else 0 := by
    simp only [followRecommendation, FinDist.pure_apply]
    rw [Finset.prod_boole]
    simp [funext_iff]
  simp_rw [recommendationExpansion_law_apply, hprod, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

/-- Following the recommendations is a Bayes–Nash equilibrium of the recommendation expansion
exactly when the rule is obedient. -/
theorem isExpandedBNE_followRecommendation_iff [Fintype Ω] [∀ i, DecidableEq (A i)]
    (G : Ω → StrategicGame I A ℝ) (ψ : FinDist Ω) (π : Ω → FinDist (∀ j, T j))
    (σ : Ω → (∀ j, T j) → FinDist (∀ j, A j)) :
    IsExpandedBNE G ψ (recommendationExpansion π σ) followRecommendation ↔
      IsObedient G ψ π σ := by
  have hslack (i : I) (s : T i) (r b : A i) : obedienceSlack G ψ π σ i s r b =
      expandedInterimPayoff G ψ (recommendationExpansion π σ) followRecommendation i s r r -
        expandedInterimPayoff G ψ (recommendationExpansion π σ) followRecommendation i s r b := by
    rw [obedienceSlack_eq_sum_mul_sub G ψ _ _
      (induces_recommendationExpansion_followRecommendation π σ), Finset.sum_eq_single r]
    · simp [followRecommendation]
    · intro ε _ hε
      simp [followRecommendation, hε]
    · simp
  constructor
  · intro h i s r b
    rw [hslack, sub_nonneg]
    exact h i s r r b (by simp [followRecommendation])
  · intro h i s ε r b hpos
    have hε : ε = r := by
      by_contra hne
      simp [followRecommendation, hne] at hpos
    subst hε
    rw [← sub_nonneg, ← hslack]
    exact h i s ε b

/-- **Information-expansion characterization of Bayes correlated equilibrium.** A decision rule
is obedient exactly when some finite information expansion has a Bayes–Nash equilibrium that
induces it in every state. The extra-signal types `E i` may be restricted to the action
universe `uA`: the forward implication uses the recommendation expansion with `E = A`,
and the reverse implication is valid for extra signals in any universe. -/
theorem isObedient_iff_exists_isExpandedBNE_induces [Fintype Ω] (G : Ω → StrategicGame I A ℝ)
    (ψ : FinDist Ω) (π : Ω → FinDist (∀ j, T j)) (σ : Ω → (∀ j, T j) → FinDist (∀ j, A j)) :
    IsObedient G ψ π σ ↔ ∃ (E : I → Type uA) (_ : ∀ i, Fintype (E i)) (q : Expansion π E)
      (β : ∀ i, T i → E i → FinDist (A i)), IsExpandedBNE G ψ q β ∧ Induces π σ q β := by
  classical
  constructor
  · intro h
    exact ⟨A, inferInstance, recommendationExpansion π σ, followRecommendation,
      (isExpandedBNE_followRecommendation_iff G ψ π σ).mpr h,
      induces_recommendationExpansion_followRecommendation π σ⟩
  · rintro ⟨E, _, q, β, hβ, hind⟩
    exact isObedient_of_isExpandedBNE_of_induces G ψ q β hβ hind

end Recommendation


end MathEconLib.GameTheory.BayesCorrelated
