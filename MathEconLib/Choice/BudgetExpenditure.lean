/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Expenditure at budget maximizers

An alternative strictly preferred to an optimum must exceed the budget. When expenditure
is continuous and preferences are locally nonsatiated, even a weakly preferred alternative
costs at least the budget, so every optimum exhausts it. Local nonsatiation uses the topology
of the choice space itself, including the relative topology when it is a subtype.
-/

@[expose] public section

set_option autoImplicit false

namespace MathEconLib

open Preferences

/-- Each open neighborhood of an alternative in the choice space contains a strictly
preferred alternative. -/
def Preferences.Preference.IsLocallyNonsatiated {X : Type*} [TopologicalSpace X]
    (R : Preference X) : Prop :=
  ∀ x (U : Set X), IsOpen U → x ∈ U → ∃ y ∈ U, R.lt x y

namespace Choice

variable {X : Type*} {R : Preference X} {c : X → ℝ} {m : ℝ} {x y : X}

/-- An alternative strictly preferred to a budget maximizer costs more than income. -/
theorem income_lt_expenditure_of_lt
    (hx : x ∈ maximizers R {z | c z ≤ m}) (hxy : R.lt x y) : m < c y :=
  lt_of_not_ge fun hy ↦ hxy.2 (((mem_maximizers R).mp hx).2 y hy)

variable [TopologicalSpace X]

/-- Under continuous expenditure and local nonsatiation, every alternative weakly
preferred to a budget maximizer costs at least income. -/
theorem income_le_expenditure_of_le (hc : Continuous c) (hR : R.IsLocallyNonsatiated)
    (hx : x ∈ maximizers R {z | c z ≤ m}) (hxy : R.le x y) : m ≤ c y := by
  apply le_of_not_gt
  intro hy
  obtain ⟨z, hz, hyz⟩ := hR y {z | c z < m} (isOpen_lt hc continuous_const) hy
  exact (income_lt_expenditure_of_lt hx (R.lt_of_le_of_lt hxy hyz)).not_ge (le_of_lt hz)

/-- A budget maximizer exhausts income under continuous expenditure and local nonsatiation. -/
theorem expenditure_eq_income_of_mem_maximizers (hc : Continuous c)
    (hR : R.IsLocallyNonsatiated) (hx : x ∈ maximizers R {z | c z ≤ m}) : c x = m :=
  le_antisymm hx.1 (income_le_expenditure_of_le hc hR hx (R.le_refl x))

end Choice
end MathEconLib
