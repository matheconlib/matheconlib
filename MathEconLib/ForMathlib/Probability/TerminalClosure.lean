/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.ForMathlib.Probability.TerminalLowerBound
public import MathEconLib.ForMathlib.MeasureTheory.FatouMartingale

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# The closed cone of bounded claims

A simple terminal value gives a constant sequence of hedges. Going in the
opposite direction, cap each approximating payoff by the claim. The truncated
payoffs have a common lower bound and converge to the claim.

For the converse, the common-bound argument for continuous processes and the
selection theorem by switching show that coverage is preserved by every
step in the Fatou closure. This gives weak-star closedness of the dominated
cone without assuming it.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {Ω I : Type*} {m : MeasurableSpace Ω} [ConditionallyCompleteLinearOrderBot I]
    [OrderTop I] {𝓕 : Filtration I m} {P : Measure Ω}
    {G : Submodule ℝ (I → Ω → ℝ)} {f : Lp ℝ ∞ P}

/-- The subspace of bounded terminal values realized by the process space. -/
@[expose] public noncomputable def terminalSpace (P : Measure Ω)
    (G : Submodule ℝ (I → Ω → ℝ)) : Submodule ℝ (Lp ℝ ∞ P) where
  carrier := {x | ∃ Y ∈ G, x =ᵐ[P] Y ⊤}
  zero_mem' := ⟨0, G.zero_mem, Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro x y ⟨X, hX, hx⟩ ⟨Y, hY, hy⟩
    exact ⟨_, G.add_mem hX hY, (Lp.coeFn_add x y).trans (hx.add hy)⟩
  smul_mem' := by
    rintro c x ⟨X, hX, hx⟩
    refine ⟨_, G.smul_mem c hX, (Lp.coeFn_smul c x).trans ?_⟩
    filter_upwards [hx] with ω hω
    simp only [Pi.smul_apply, hω]

/-- Bounded claims covered by admissible limits. -/
@[expose] public def coveredCone (𝓕 : Filtration I m) (P : Measure Ω)
    (G : Submodule ℝ (I → Ω → ℝ)) : Set (Lp ℝ ∞ P) :=
  {x | Covered 𝓕 P G x}

variable [TopologicalSpace I]

namespace IsStableProcessSpace

/-- A claim dominated by a single elementary process is covered. -/
public lemma covered_of_le (hg : IsStableProcessSpace 𝓕 G) {X : I → Ω → ℝ}
    (hx : X ∈ G) {g : Ω → ℝ} (hle : g ≤ᵐ[P] X ⊤) : Covered 𝓕 P G g := by
  obtain ⟨C, hc⟩ := hg.bound _ hx
  refine ⟨fun _ ↦ X, -C, fun _ ↦ hx, fun _ ↦ ae_of_all _ fun ω t ↦ ?_, ?_, ?_, ?_⟩
  · exact (abs_le.mp (hc t ω)).1
  · intro ε hε δ hδ
    refine ⟨0, fun _ _ _ _ ↦ ?_⟩
    simpa [hε.not_ge] using hδ
  · intro ε hε δ hδ
    refine ⟨0, fun _ _ _ _ u _ H _ _ n ↦ ?_⟩
    simpa [gridTransform, hε.not_ge] using hδ
  · filter_upwards [hle] with ω hω
    exact fun _ h ↦ Eventually.of_forall fun _ ↦ (sub_le_self _ h.le).trans hω

/-- Every simple process has a representative in the bounded terminal space. -/
public lemma terminal_repr (hg : IsStableProcessSpace 𝓕 G) (P : Measure Ω)
    {X : I → Ω → ℝ} (hx : X ∈ G) :
    ∃ x ∈ terminalSpace P G, x =ᵐ[P] X ⊤ := by
  obtain ⟨C, hc⟩ := hg.bound _ hx
  have hm : MemLp (X ⊤) ∞ P :=
    memLp_top_of_bound (hg.measurable hx ⊤).aestronglyMeasurable C (ae_of_all _ (hc _))
  exact ⟨_, ⟨X, hx, hm.coeFn_toLp⟩, hm.coeFn_toLp⟩

variable [IsProbabilityMeasure P]

/-- Truncating the approximants above at the claim gives a single lower-bounded
almost sure limit in the terminal cone. -/
public theorem fatouClosure_of_covered (hg : IsStableProcessSpace 𝓕 G)
    (h : f ∈ coveredCone 𝓕 P G) :
    Lp.FatouClosure {x | ∃ g ∈ terminalSpace P G, x ≤ g} f := by
  obtain ⟨Y, b, hy, hb, _, he⟩ := Covered.uniform_limit h
  choose v hv hv' using fun n ↦ hg.terminal_repr P (hy n)
  refine .limit (u := fun n ↦ v n ⊓ f) (b := min b (-‖f‖))
    (fun n ↦ .base ⟨v n, hv n, inf_le_left⟩) ?_ ?_
  · intro n
    have hf : ∀ᵐ ω ∂P, ‖f ω‖ ≤ ‖f‖ := by
      simpa only [Lp.norm_def, toReal_eLpNorm] using ae_le_lpNorm_exponent_top (Lp.memLp f)
    filter_upwards [hb n, hv' n, hf, Lp.coeFn_inf (v n) f] with ω hω hw hl hi
    rw [hi, Pi.inf_apply, hw]
    exact min_le_min (hω ⊤) (abs_le.mp hl).1
  · filter_upwards [he, ae_all_iff.mpr hv', ae_all_iff.mpr fun n ↦ Lp.coeFn_inf (v n) f]
      with ω ⟨y, hy', hle⟩ hw hi
    have ht := (hy'.tendsto_at ⊤).min (tendsto_const_nhds (x := f ω))
    rw [min_eq_right hle] at ht
    simpa only [hi, Pi.inf_apply, hw] using ht

variable [OrderTopology I] [SecondCountableTopology I] [DenselyOrdered I]

/-- Coverage is stable under arbitrary iterations of lower-bounded limits,
provided that a unit event cannot be covered for free and a unit profit at
vanishing risk has vanishing probability. -/
public theorem covered_of_fatouClosure (hg : IsStableProcessSpace 𝓕 G)
    (ht : Payoff.NoSmallLoss P (G.map (LinearMap.proj ⊤)))
    (hna : NoCoveredEvent 𝓕 P G)
    (h : Lp.FatouClosure {x | ∃ g ∈ terminalSpace P G, x ≤ g} f) :
    f ∈ coveredCone 𝓕 P G := by
  induction h with
  | @base f hf =>
    obtain ⟨g, ⟨X, hx, he⟩, hle⟩ := hf
    exact hg.covered_of_le hx (((Lp.coeFn_le _ _).mpr hle).trans_eq he)
  | @limit u f b _ hb he ih =>
    let a := |b| + 2
    have ha : 0 < a := by unfold a; positivity
    have hab : -a < b - 1 := by unfold a; linarith only [neg_abs_le b]
    refine covered_of_candidates hg ht ha fun r hr ↦ ?_
    have hr' := half_pos hr
    have he' : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ {ω | u n ω < f ω - r / 2} := by
      filter_upwards [he] with ω hω
      filter_upwards [hω.eventually (le_mem_nhds (sub_lt_self _ hr'))] with n hn
      exact not_lt.mpr hn
    obtain ⟨n, hn⟩ := (eventually_small_probability (fun n ↦ measurableSet_lt
      (Lp.stronglyMeasurable (u n)).measurable
      ((Lp.stronglyMeasurable f).measurable.sub measurable_const)) he' hr').exists
    obtain ⟨X, hx⟩ := hg.candidate_of_covered ht hna (Lp.stronglyMeasurable
      (u n)).measurable (hb n) (ih n) ha hab hr'
    refine ⟨X, hx.mem, hx.lower, ?_⟩
    refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
      ((add_le_add hn hx.shortfall).trans_eq (add_halves r)))
    intro ω hω
    change X ⊤ ω < f ω - r at hω
    change u n ω < f ω - r / 2 ∨ X ⊤ ω < u n ω - r / 2
    exact or_iff_not_imp_left.mpr fun h ↦ by linarith

/-- Exact closedness, with the weak-star topology for bounded claims paired with
integrable random variables. -/
public theorem coveredCone_eq_weakStarClosure (hg : IsStableProcessSpace 𝓕 G)
    (ht : Payoff.NoSmallLoss P (G.map (LinearMap.proj ⊤)))
    (hna : NoCoveredEvent 𝓕 P G) :
    coveredCone 𝓕 P G = Lp.weakStarClosure {x | ∃ g ∈ terminalSpace P G, x ≤ g} := by
  ext f
  rw [← Lp.fatouClosure_lower_iff]
  exact ⟨hg.fatouClosure_of_covered, hg.covered_of_fatouClosure ht hna⟩

end IsStableProcessSpace

end ProbabilityTheory
