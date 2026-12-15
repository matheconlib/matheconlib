/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.Primitives

/-!
# When does a loss of schooling require population decline?

A consequence of the schooling cutoff and ordered innovation in equations (8) and (12).

Necessary conditions for a schooling relapse. These are order implications,
not a claim that population must be nondecreasing in the Galor–Weil model.
Only weak joint order of innovation and the exact schooling cutoff are used.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828. [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil

/-- Innovation preserves the componentwise order on economically admissible inputs. -/
def InnovationOrder (P : Model) : Prop :=
  ∀ e₁ e₂ L₁ L₂ : ℝ, 0 ≤ e₁ → e₁ ≤ e₂ → 0 < L₁ → L₁ ≤ L₂ →
    P.innov e₁ L₁ ≤ P.innov e₂ L₂

/-- The exact zero-schooling region, restricted to nonnegative innovation. -/
def SchoolCutoff (P : Model) (b : ℝ) : Prop :=
  ∀ g : ℝ, 0 ≤ g → (P.E g = 0 ↔ g ≤ b)

/-- Relative to any positive-schooling parent, a zero-schooling parent must
have strictly less education or strictly smaller population scale. -/
theorem school_relapse_requires_lower_input {P : Model} {b : ℝ} {a d : State}
    (h : P.Regular) (ho : InnovationOrder P) (hb : SchoolCutoff P b)
    (va : viable P a) (vd : viable P d)
    (ha : 0 < school P a) (hd : school P d = 0) :
    d.e < a.e ∨ d.L < a.L := by
  by_contra hn
  have he : a.e ≤ d.e := le_of_not_gt (fun hh => hn (Or.inl hh))
  have hL : a.L ≤ d.L := le_of_not_gt (fun hh => hn (Or.inr hh))
  have ga : 0 ≤ rate P a := h.2.2.2.2.2.2.2.2.2 _ _ va.1 va.2.2.2.1
  have gd : 0 ≤ rate P d := h.2.2.2.2.2.2.2.2.2 _ _ vd.1 vd.2.2.2.1
  have horder : rate P a ≤ rate P d := ho _ _ _ _ va.1 he va.2.2.2.1 hL
  have hlow : rate P d ≤ b := (hb _ gd).mp hd
  have hzero : school P a = 0 := (hb _ ga).mpr (horder.trans hlow)
  exact ha.ne' hzero

/-- After takeoff from an uneducated parent, every later zero-schooling parent
must lie strictly below that parent's population scale. No path monotonicity
or monotonicity of the schooling response is required. -/
theorem school_relapse_requires_scale_loss {P : Model} {b : ℝ} {a d : State}
    (h : P.Regular) (ho : InnovationOrder P) (hb : SchoolCutoff P b)
    (va : viable P a) (vd : viable P d) (he : a.e = 0)
    (ha : 0 < school P a) (hd : school P d = 0) : d.L < a.L := by
  rcases school_relapse_requires_lower_input h ho hb va vd ha hd with hh | hh
  · rw [he] at hh
    exact (not_lt_of_ge vd.1 hh).elim
  · exact hh

/-- Optimal fertility is below replacement exactly when the per-child time
cost exceeds the preferred child-time share, or income is below the indicated
threshold. At cost = γ the income threshold is exactly the subsistence frontier. -/
theorem births_lt_one_iff {P : Model} {s : State}
    (h : P.Regular) (v : viable P s) :
    births P s < 1 ↔
      P.γ < cost P (school P s) ∨
      (cost P (school P s) ≤ P.γ ∧
        z P s < P.c / (1 - cost P (school P s))) := by
  have hk := (positive h v).2.1
  have hz : 0 < z P s := h.2.2.2.2.1.trans v.2.2.2.2
  rw [births, div_lt_one hk, time]
  by_cases hg : P.γ < cost P (school P s)
  · exact iff_of_true ((min_le_left _ _).trans_lt hg) (Or.inl hg)
  · have hkg : cost P (school P s) ≤ P.γ := le_of_not_gt hg
    have hk1 : 0 < 1 - cost P (school P s) := sub_pos.mpr (hkg.trans_lt h.2.2.2.1)
    rw [min_lt_iff]
    simp only [hg, false_or, hkg, true_and]
    rw [sub_lt_comm, lt_div_iff₀ hz, lt_div_iff₀ hk1]
    rw [mul_comm]

/-- The replacement boundary includes equality of the per-child cost and γ. -/
theorem births_lt_one_at_cost_eq {P : Model} {s : State}
    (h : P.Regular) (v : viable P s) (hk : cost P (school P s) = P.γ) :
    births P s < 1 ↔ z P s < frontier P := by
  rw [births_lt_one_iff h v, hk]
  simp [frontier]

/-- On any viable recursive path, the scale loss is measured at the parents
of the positive-schooling and zero-schooling cohorts. -/
theorem return_to_zero_requires_scale_loss {P : Model} {b : ℝ}
    {r : ℕ → State} {i t : ℕ}
    (h : P.Regular) (ho : InnovationOrder P) (hb : SchoolCutoff P b)
    (hv : ∀ j, viable P (r j)) (hs : ∀ j, r (j + 1) = step P (r j))
    (he : (r i).e = 0) (hi : 0 < (r (i + 1)).e) (ht : (r (t + 1)).e = 0) :
    (r t).L < (r i).L := by
  apply school_relapse_requires_scale_loss h ho hb (hv i) (hv t) he
  · simpa only [hs i, step] using hi
  · simpa only [hs t, step] using ht

/-- Strict endpoint population loss forces a below-replacement fertility
choice at some intervening date. -/
theorem scale_loss_requires_contraction {P : Model} {r : ℕ → State} {i t : ℕ}
    (hv : ∀ j, viable P (r j)) (hs : ∀ j, r (j + 1) = step P (r j))
    (hit : i ≤ t) (hlt : (r t).L < (r i).L) :
    ∃ j, i ≤ j ∧ j < t ∧ births P (r j) < 1 := by
  by_contra hn
  have hstep (j : ℕ) (hij : i ≤ j) (hjt : j < t) : (r j).L ≤ (r (j + 1)).L := by
    have hnge : 1 ≤ births P (r j) := le_of_not_gt (fun hh => hn ⟨j, hij, hjt, hh⟩)
    rw [hs j]
    change (r j).L ≤ births P (r j) * (r j).L
    exact (le_mul_iff_one_le_left (hv j).2.2.2.1).mpr hnge
  have hmono (j : ℕ) (hij : i ≤ j) (hjt : j ≤ t) : (r i).L ≤ (r j).L := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact (ih (Nat.le_of_succ_le hjt)).trans (hstep j hij hjt)
  exact hlt.not_ge (hmono t hit le_rfl)

/-- A return to zero schooling after takeoff from zero education requires at
least one intervening below-replacement optimal fertility choice. -/
theorem return_to_zero_requires_contraction {P : Model} {b : ℝ}
    {r : ℕ → State} {i t : ℕ}
    (h : P.Regular) (ho : InnovationOrder P) (hb : SchoolCutoff P b)
    (hv : ∀ j, viable P (r j)) (hs : ∀ j, r (j + 1) = step P (r j))
    (hit : i ≤ t) (he : (r i).e = 0) (hi : 0 < (r (i + 1)).e)
    (ht : (r (t + 1)).e = 0) :
    ∃ j, i ≤ j ∧ j < t ∧ births P (r j) < 1 :=
  scale_loss_requires_contraction hv hs hit
    (return_to_zero_requires_scale_loss h ho hb hv hs he hi ht)

/-- Noncontracting fertility prevents schooling from returning to zero after
an onset from an uneducated parent. This is a sufficient condition, not an
assertion that all viable Galor--Weil paths have noncontracting fertility. -/
theorem no_school_relapse_of_no_contractions {P : Model} {b : ℝ}
    {r : ℕ → State} {i t : ℕ}
    (h : P.Regular) (ho : InnovationOrder P) (hb : SchoolCutoff P b)
    (hv : ∀ j, viable P (r j)) (hs : ∀ j, r (j + 1) = step P (r j))
    (hit : i ≤ t) (he : (r i).e = 0) (hi : 0 < (r (i + 1)).e)
    (hn : ∀ j, i ≤ j → j < t → 1 ≤ births P (r j)) :
    0 < (r (t + 1)).e := by
  apply lt_of_le_of_ne (hv (t + 1)).1
  intro hz
  obtain ⟨j, hij, hjt, hj⟩ := return_to_zero_requires_contraction h ho hb hv hs hit he hi hz.symm
  exact hj.not_ge (hn j hij hjt)

end MathEconLibExamples.Macroeconomics.GalorWeil
end
