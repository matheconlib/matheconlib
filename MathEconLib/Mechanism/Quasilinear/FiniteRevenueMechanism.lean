/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Mechanism.Core.DeterministicICCompatibility
public import MathEconLib.Mechanism.Quasilinear.FiniteRevenue

/-!
# One-buyer incentive and revenue compatibility

An actual opt-out report always returns the pure outside outcome and charges zero. True types
remain `T`; intended reports are `some t`. The existing comparison-taking incentive predicate
then expresses every finite IC constraint and every zero-outside-utility participation constraint,
including zero-probability types. Lottery values use supplied cardinal expected utility and money
is quasilinear. This adds no generic reservation, prior or Bayesian incentive interface.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Mechanism.Quasilinear.FiniteRevenue

variable {T O : Type*} [Fintype O]

/-- Reports include an always available opt-out, separately from the true type carrier. -/
noncomputable def oneBuyerMechanism (outside : O) (allocation : T → FinDist O)
    (payment : T → ℝ) : Mechanism Unit (fun _ ↦ Option T) (FinDist O) := by
  classical
  exact { outcome := fun a ↦ (a ()).elim (FinDist.pure outside) allocation
          transfer := fun _ a ↦ -((a ()).elim 0 payment) }

/-- Private quasilinear values evaluate each lottery before adding the signed receipt. -/
noncomputable def oneBuyerEnvironment (value : T → O → ℝ) :
    QuasilinearEnvironment Unit (fun _ ↦ T) (FinDist O) :=
  QuasilinearEnvironment.ofPrivate fun _ t lottery ↦ lottery.expect (value t)

/-- The payment charged at an intended report is the supplied payment. -/
@[simp] theorem oneBuyerMechanism_payment_some (outside : O) (allocation : T → FinDist O)
    (payment : T → ℝ) (t : T) :
    (oneBuyerMechanism outside allocation payment).payment () (fun _ ↦ some t) = payment t := by
  simp [oneBuyerMechanism, Mechanism.payment]

/-- The existing seller-revenue definition agrees with the supplied buyer payment. -/
@[simp] theorem oneBuyerMechanism_revenue_some (outside : O) (allocation : T → FinDist O)
    (payment : T → ℝ) (t : T) :
    (oneBuyerMechanism outside allocation payment).revenue (fun _ ↦ some t) = payment t := by
  simp [oneBuyerMechanism, Mechanism.revenue]

/-- Averaging existing mechanism revenue is exactly the finite expected payment. -/
theorem expectedRevenue_eq_expect_payment [Fintype T] (d : FinDist T) (outside : O)
    (allocation : T → FinDist O) (payment : T → ℝ) :
    d.expect (fun t ↦ (oneBuyerMechanism outside allocation payment).revenue
      (fun _ ↦ some t)) = d.expect payment :=
  congrArg d.expect (funext (oneBuyerMechanism_revenue_some outside allocation payment))

/-- The public incentive predicate with intended report `some` includes both IC and actual exit.
The true profile is fixed on each side. No positive-mass assumption is imposed on true types. -/
theorem isDSICWith_iff_nonneg_slacks (outside : O) (value : T → O → ℝ)
    (houtside : ∀ t, value t outside = 0) (allocation : T → FinDist O) (payment : T → ℝ) :
    (oneBuyerMechanism outside allocation payment).IsDSICWith
      (fun i θ c d ↦ (oneBuyerEnvironment value).consequenceUtility i θ c ≤
        (oneBuyerEnvironment value).consequenceUtility i θ d)
      (fun _ ↦ some) ↔
      (∀ t s, 0 ≤ icSlack value allocation payment t s) ∧
        ∀ t, 0 ≤ truthfulUtility value allocation payment t := by
  rw [Mechanism.isDSICWith_iff]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, ?_⟩
  · intro t s
    simpa only [QuasilinearEnvironment.consequenceUtility, oneBuyerEnvironment,
      QuasilinearEnvironment.ofPrivate, oneBuyerMechanism, Function.update_self, Option.elim_some,
      icSlack, truthfulUtility, ← sub_eq_add_neg, sub_nonneg] using
      h (fun _ ↦ t) () (fun _ ↦ some s)
  · intro t
    simpa only [QuasilinearEnvironment.consequenceUtility, oneBuyerEnvironment,
      QuasilinearEnvironment.ofPrivate, oneBuyerMechanism, Function.update_self, Option.elim_some,
      Option.elim_none, FinDist.expect_pure, houtside, neg_zero, zero_add,
      truthfulUtility, sub_eq_add_neg] using h (fun _ ↦ t) () (fun _ ↦ none)
  · rintro ⟨hIC, hIR⟩ θ ⟨⟩ a
    simp only [QuasilinearEnvironment.consequenceUtility, oneBuyerEnvironment,
      QuasilinearEnvironment.ofPrivate, oneBuyerMechanism, Function.update_self, Option.elim_some]
    cases hreport : a () with
    | none =>
      simpa only [Option.elim_none, FinDist.expect_pure, houtside, neg_zero, zero_add,
        truthfulUtility, sub_eq_add_neg] using hIR (θ ())
    | some s =>
      simpa only [Option.elim_some, icSlack, truthfulUtility, ← sub_eq_add_neg, sub_nonneg] using
        hIC (θ ()) s

end MathEconLib.Mechanism.Quasilinear.FiniteRevenue
