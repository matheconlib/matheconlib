/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.RomanoShaikh.Coverage
public import MathEconLib.Statistics.RomanoShaikh.Stopping
import Mathlib.Tactic.Linarith

/-!
# Limit statements and finite stopping for the subsampling procedure

The ε-form guarantees in `Coverage` imply the limsup and liminf statements
in the paper. For a finite family, an accepting stage exists after at most
as many deletions as there are hypotheses.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace MathEconLib.Statistics.RomanoShaikh

export Subsampling (sqrt_blockRate)

variable {Ω E Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
variable {T : Score E Θ} {I : Set Θ} {b : ℕ → ℕ} {p : ℝ}

/-- In a finite parameter space, the accepted set is reached at a finite stage. -/
theorem finite_stop [Fintype Θ] (P : Sample Ω E) (h : Regular T I)
    {n m : ℕ} (hfit : m ≤ n) (hp : 0 < p) (hp1 : p ≤ 1) (ω : Ω) :
    ∃ j ≤ Fintype.card Θ,
      (∀ θ ∈ stages (observed P T n) (critical P T n m p) (fun _ => Set.univ) ω j,
        observed P T n ω θ ≤ critical P T n m p ω
          (stages (observed P T n) (critical P T n m p) (fun _ => Set.univ) ω j)) ∧
      region P T n m p ω =
        stages (observed P T n) (critical P T n m p) (fun _ => Set.univ) ω j :=
  exists_algorithm_stop_le_card _ _ ω (critical_mono P h hfit hp hp1 ω)

/-- Pointwise error and coverage in limsup and liminf form. -/
theorem pointwise_limits {P : Sample Ω E}
    (hg : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Guarantees P T I n (b n) p ε) :
    limsup (fun n => P.μ.real (falseRejection P T I n (b n) p)) atTop ≤ 1 - p ∧
      p ≤ liminf (fun n => P.μ.real {ω | I ⊆ region P T n (b n) p ω}) atTop := by
  constructor
  · apply le_of_forall_pos_le_add
    intro ε hε
    apply limsup_le_of_le (isCoboundedUnder_le_of_le _ (fun _ => measureReal_nonneg))
    filter_upwards [hg ε hε] with n hn using hn.fwer
  · apply le_of_forall_pos_le_add
    intro ε hε
    rw [← sub_le_iff_le_add]
    apply le_liminf_of_le (isCoboundedUnder_ge_of_le _ (fun _ => measureReal_le_one))
    filter_upwards [hg ε hε] with n hn using hn.coverage

/-- Uniform coverage in the literal order of equation (3), taking the
worst-case coverage within each sample size before taking the lower limit. -/
theorem uniform_limit {D : Type*} [Nonempty D] {P : D → Sample Ω E} {J : D → Set Θ}
    (hg : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ d, Guarantees (P d) T (J d) n (b n) p ε) :
    p ≤ liminf (fun n => ⨅ d, (P d).μ.real {ω | J d ⊆ region (P d) T n (b n) p ω}) atTop := by
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [← sub_le_iff_le_add]
  refine le_liminf_of_le (isCoboundedUnder_ge_of_le _ (x := (1 : ℝ)) ?_) ?_
  · intro n
    obtain ⟨d⟩ := ‹Nonempty D›
    refine (ciInf_le ?_ d).trans measureReal_le_one
    exact ⟨0, by rintro _ ⟨d', rfl⟩; exact measureReal_nonneg⟩
  · filter_upwards [hg ε hε] with n hn using le_ciInf (fun d => (hn d).coverage)

end MathEconLib.Statistics.RomanoShaikh
