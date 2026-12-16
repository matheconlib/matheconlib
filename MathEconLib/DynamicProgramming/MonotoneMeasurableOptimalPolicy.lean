/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ComparativeStatics.Topkis
public import MathEconLib.DynamicProgramming.BellmanInformationOrder
public import MathEconLib.ForMathlib.KuratowskiRyllNardzewski

/-!
# Monotone measurable optimal policy: selector + Topkis + Bellman composition

The composition lane, in one place. A parameterized maximization problem —
read `θ` as a Bellman state or type, `C θ` as the feasible menu, `f θ x` as
the one-period Bellman objective (reward plus discounted continuation) —
with three independent inputs:

* **Selector (Kuratowski–Ryll-Nardzewski + Berge).** Hemicontinuous feasible
  correspondence with nonempty compact values in a Polish action space and a
  jointly continuous objective admit a measurable maximizer selector
  (`Berge.exists_measurable_maximizer_selector`): a measurable greedy policy.
* **Topkis (monotone comparative statics).** Supermodularity in the action
  and increasing differences in action and parameter make the maximizer
  correspondence rise in the strong set order
  (`ComparativeStatics.strongSetLE_ofValue_of_supermodular_of_increasingDifferences`).
* **Bellman information order.** Enlarging the feasible menu raises the
  value (`FiniteMarkovDecisionProblem.value_of_information_nonneg` in the
  finite theory; `Berge.measurable_maximizer_selector_and_value_mono_of_subset`
  here).

Composed conclusions:

* `exists_measurable_optimal_policy_and_strongSetLE_argmax`: a measurable
  optimal policy exists, and the argmax correspondence rises in the strong
  set order with the parameter and the feasible correspondence.
* `exists_monotone_measurable_optimal_policy`: under a unique maximizer at
  every parameter, the measurable optimal policy can be taken **monotone**
  in the parameter — measurability from KRN/Berge, monotonicity from Topkis,
  optimality and value attainment from Berge, in a single policy function.

Exact labels and kill criteria. Classical inputs (Berge 1963;
Kuratowski–Ryll-Nardzewski 1965; Topkis 1978; Bellman 1957), composed here;
candidate-novel as a formalized bridge, not claimed as new mathematics.
The metric/Polish hypothesis on the action space is essential for the
selector: in a non-metric codomain upper hemicontinuity does not imply weak
measurability (open sets need not be `Fσ`), and no measurable selector is
claimed there — that route is killed, not merely unproved. Without unique
maximizers, a monotone *measurable* selector is not claimed: Topkis gives
strong-set-order monotonicity of the argmax correspondence, KRN gives a
measurable selection, and the two need not coincide. No relation between
the lattice order and the metric topology on actions is assumed or needed.

## References

* Claude Berge, *Topological Spaces* (1963), Chapter VI.
* Kazimierz Kuratowski and Czesław Ryll-Nardzewski, "A general theorem on
  selectors", *Bulletin de l'Académie Polonaise des Sciences* 13 (1965).
* Donald M. Topkis, "Minimizing a Submodular Function on a Lattice",
  *Operations Research* 26(2) (1978), 305–321.
* Richard Bellman, *Dynamic Programming* (1957), Princeton University Press.

## Tags

monotone measurable optimal policy, measurable greedy policy, Topkis,
supermodularity, increasing differences, Berge maximum theorem,
Kuratowski Ryll-Nardzewski measurable selection, Bellman policy,
monotone comparative statics, strong set order
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace MathEconLib.DynamicProgramming

variable {Θ X : Type*} [Preorder Θ] [TopologicalSpace Θ] [MeasurableSpace Θ]
  [BorelSpace Θ] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompleteSpace X] [Lattice X]
  {C : Θ → Set X} {f : Θ → X → ℝ}

omit [Preorder Θ] [TopologicalSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompleteSpace X] [Lattice X] in
/-- The Berge argmax correspondence is the value-induced choice function of
the objective: the dictionary between the Berge/KRN selector theory and the
Topkis/Milgrom–Shannon comparative-statics theory. -/
theorem Berge.argmaxSet_eq_ofValue (θ : Θ) :
    Berge.argmaxSet C f θ = Choice.ChoiceFunction.ofValue (f θ) (C θ) := by
  ext x
  simp only [Berge.mem_argmaxSet, Choice.ChoiceFunction.mem_ofValue,
    IsMaxOn, IsMaxFilter, Filter.eventually_principal]

/-- **Measurable optimal policy + Topkis strong set order.** Under Berge's
hypotheses with a Polish lattice action space, supermodularity in the action,
increasing differences in action and parameter, and feasible sets rising in
the strong set order: there is a measurable optimal policy attaining the
Berge value at every parameter, and the argmax correspondence rises in the
strong set order. The policy is measurable (KRN/Berge); the correspondence
is monotone (Topkis). Without unique maximizers the policy itself is not
claimed monotone. -/
theorem exists_measurable_optimal_policy_and_strongSetLE_argmax
    (hC : ∀ θ, IsCompact (C θ)) (hCne : ∀ θ, (C θ).Nonempty)
    (hf : Continuous fun p : Θ × X => f p.1 p.2)
    (hU : UpperHemicontinuous C) (hL : LowerHemicontinuous C)
    (hsuper : ∀ θ, ComparativeStatics.Supermodular (f θ))
    (hincr : ComparativeStatics.IncreasingDifferences fun x θ => f θ x)
    (hCmono : ∀ ⦃θ θ' : Θ⦄, θ ≤ θ' → StrongSetLE (C θ) (C θ')) :
    (∃ σ : Θ → X, Measurable σ ∧
      (∀ θ, σ θ ∈ Berge.argmaxSet C f θ) ∧
      ∀ θ, Berge.maxValue C f θ = f θ (σ θ)) ∧
    ∀ ⦃θ θ' : Θ⦄, θ ≤ θ' →
      StrongSetLE (Berge.argmaxSet C f θ) (Berge.argmaxSet C f θ') := by
  refine ⟨Berge.exists_measurable_maximizer_selector hC hCne hf hU hL,
    fun {θ θ'} hθ => ?_⟩
  rw [Berge.argmaxSet_eq_ofValue, Berge.argmaxSet_eq_ofValue]
  exact ComparativeStatics.strongSetLE_ofValue_of_supermodular_of_increasingDifferences
    hsuper hincr hθ (hCmono hθ)

/-- **Monotone measurable optimal policy** (selector + Topkis + Bellman
composition). Under Berge's hypotheses with a Polish lattice action space,
supermodularity in the action, increasing differences in action and
parameter, feasible sets rising in the strong set order, and a unique
maximizer at every parameter, there is a single policy function that is
simultaneously measurable in the state/parameter, monotone in the
state/parameter, feasible and optimal everywhere, and attains the Berge
(Bellman) value. Measurability is Kuratowski–Ryll-Nardzewski via Berge;
monotonicity is Topkis via Milgrom–Shannon; uniqueness is what identifies
the measurable selector with the monotone maximizer. -/
theorem exists_monotone_measurable_optimal_policy
    (hC : ∀ θ, IsCompact (C θ)) (hCne : ∀ θ, (C θ).Nonempty)
    (hf : Continuous fun p : Θ × X => f p.1 p.2)
    (hU : UpperHemicontinuous C) (hL : LowerHemicontinuous C)
    (hsuper : ∀ θ, ComparativeStatics.Supermodular (f θ))
    (hincr : ComparativeStatics.IncreasingDifferences fun x θ => f θ x)
    (hCmono : ∀ ⦃θ θ' : Θ⦄, θ ≤ θ' → StrongSetLE (C θ) (C θ'))
    (hunique : ∀ θ, ∀ x ∈ Berge.argmaxSet C f θ,
      ∀ y ∈ Berge.argmaxSet C f θ, x = y) :
    ∃ σ : Θ → X, Measurable σ ∧ Monotone σ ∧
      (∀ θ, σ θ ∈ Berge.argmaxSet C f θ) ∧
      ∀ θ, Berge.maxValue C f θ = f θ (σ θ) := by
  obtain ⟨σ, hσmeas, hσargmax, hσvalue⟩ :=
    Berge.exists_measurable_maximizer_selector hC hCne hf hU hL
  refine ⟨σ, hσmeas, ?_, hσargmax, hσvalue⟩
  -- Uniqueness identifies the argmax correspondence with `{σ θ}`, and Topkis
  -- monotonicity of unique maximizers applies to `σ` itself.
  have hsingleton : ∀ θ,
      Choice.maximizers (Preferences.Preference.ofUtility (f θ)) (C θ) =
        {σ θ} := by
    intro θ
    ext x
    constructor
    · intro hx
      have hxargmax : x ∈ Berge.argmaxSet C f θ := by
        rw [Berge.argmaxSet_eq_ofValue]
        exact hx
      exact Set.mem_singleton_iff.mpr (hunique θ x hxargmax (σ θ) (hσargmax θ))
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      have hmem : σ θ ∈ Berge.argmaxSet C f θ := hσargmax θ
      rw [Berge.argmaxSet_eq_ofValue] at hmem
      exact hmem
  exact ComparativeStatics.monotone_of_maximizers_eq_singleton_of_cardinal
    hsuper hincr hCmono hsingleton

end MathEconLib.DynamicProgramming
