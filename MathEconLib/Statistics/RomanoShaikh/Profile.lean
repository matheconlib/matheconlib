/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.RomanoShaikh.Coverage

/-!
# Profile inference for functions of the identified set

Romano and Shaikh (2010), pp. 183–184, equations (24)–(26), Algorithm 2.2,
and Theorem 2.4: <https://home.uchicago.edu/~amshaikh/webfiles/idset.pdf>.
The statistic is the fiber infimum of the already normalized score. Algorithm
2.2 applies the step-down procedure directly to this statistic on the image
parameter space; it is not the image of the original confidence region.

Surjectivity rules out empty fibers. Lower boundedness ensures real fiber
infima; upper boundedness ensures real candidate suprema. Measurability of the
profiled oracle root is an explicit premise, not inferred from pointwise
measurability of the original scores. The asymptotic assumptions concern the
actual profiled oracle law.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace MathEconLib.Statistics.RomanoShaikh

variable {Ω E Θ Λ D : Type*}

/-- Equation (24): infimum over the full fiber, including parameters outside I. -/
def profile (T : Score E Θ) (f : Θ → Λ) : Score E Λ :=
  fun n x z => sInf (T n x '' {θ | f θ = z})

/-- Each profile is bounded above by every original score in its fiber. -/
lemma profile_le (T : Score E Θ) (f : Θ → Λ) (n : ℕ) (x : Fin n → E)
    (hlo : BddBelow (range (T n x))) (θ : Θ) :
    profile T f n x (f θ) ≤ T n x θ :=
  csInf_le (hlo.mono (image_subset_range _ _)) ⟨θ, rfl, rfl⟩

/-- The defining lower-bound property of a nonempty fiber infimum. -/
lemma le_profile (T : Score E Θ) (f : Θ → Λ) (hf : Function.Surjective f)
    (n : ℕ) (x : Fin n → E) (z : Λ) (a : ℝ)
    (ha : ∀ θ, f θ = z → a ≤ T n x θ) : a ≤ profile T f n x z := by
  obtain ⟨θ, hθ⟩ := hf z
  unfold profile
  apply le_csInf (s := T n x '' {θ | f θ = z}) ⟨T n x θ, θ, hθ, rfl⟩
  rintro _ ⟨θ', hθ', rfl⟩
  exact ha θ' hθ'

lemma le_profile_iff (T : Score E Θ) (f : Θ → Λ) (hf : Function.Surjective f)
    (n : ℕ) (x : Fin n → E) (hlo : BddBelow (range (T n x)))
    (z : Λ) (a : ℝ) :
    a ≤ profile T f n x z ↔ ∀ θ, f θ = z → a ≤ T n x θ := by
  constructor
  · intro h θ hθ
    subst z
    exact h.trans (profile_le T f n x hlo θ)
  · exact le_profile T f hf n x z a

/-- A common original upper bound also bounds every fiber infimum. -/
lemma profile_bddAbove (T : Score E Θ) (f : Θ → Λ) (hf : Function.Surjective f)
    (n : ℕ) (x : Fin n → E) (hlo : BddBelow (range (T n x)))
    (hhi : BddAbove (range (T n x))) : BddAbove (range (profile T f n x)) := by
  obtain ⟨a, ha⟩ := hhi
  refine ⟨a, ?_⟩
  rintro _ ⟨z, rfl⟩
  obtain ⟨θ, rfl⟩ := hf z
  exact (profile_le T f n x hlo θ).trans (ha (mem_range_self θ))

variable [MeasurableSpace Ω] [MeasurableSpace E]

/-- Construct profiled regularity from explicit boundedness and oracle measurability. -/
lemma profile_regular (T : Score E Θ) (f : Θ → Λ) (hf : Function.Surjective f)
    {I : Set Θ} (hI : I.Nonempty)
    (hlo : ∀ n x, BddBelow (range (T n x)))
    (hhi : ∀ n x, BddAbove (range (T n x)))
    (hm : ∀ n, Measurable (supremum (profile T f) (f '' I) n)) :
    Regular (profile T f) (f '' I) :=
  ⟨hI.image f, fun n x => profile_bddAbove T f hf n x (hlo n x) (hhi n x), hm⟩

/-- Algorithm 2.2 with the subsampling critical values (25). -/
def profileRegion (P : Sample Ω E) (T : Score E Θ) (f : Θ → Λ)
    (n b : ℕ) (p : ℝ) : Ω → Set Λ := region P (profile T f) n b p

/-- Theorem 2.4(i), in eventual-error form, for the actual profiled oracle law.
The profiled regularity premises are supplied explicitly. -/
theorem profile_pointwise (P : Sample Ω E) (T : Score E Θ) (f : Θ → Λ)
    (I : Set Θ) (hf : Function.Surjective f) (hI : I.Nonempty)
    (hlo : ∀ n x, BddBelow (range (T n x)))
    (hhi : ∀ n x, BddAbove (range (T n x)))
    (hm : ∀ n, Measurable (supremum (profile T f) (f '' I) n))
    {b : ℕ → ℕ} (hb : BlockRate b) (F : ProbabilityMeasure ℝ)
    (hweak : Tendsto (oracleLaw P (profile T f)
      (profile_regular T f hf hI hlo hhi hm)) atTop (𝓝 F))
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : IsLeast {x : ℝ | p ≤ (F : Measure ℝ).real (Iic x)} q)
    (hcont : ContinuousAt (fun x : ℝ => (F : Measure ℝ).real (Iic x)) q) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      Guarantees P (profile T f) (f '' I) n (b n) p ε :=
  pointwise P (profile_regular T f hf hI hlo hhi hm) hb F hweak hp0 hp1 hq hcont

/-- Theorem 2.4(ii): equation (26) is imposed on the profiled oracle law,
with the common sample-size threshold preceding the model index. -/
theorem profile_uniform (P : D → Sample Ω E) (T : Score E Θ) (f : Θ → Λ)
    (I : D → Set Θ) (hf : Function.Surjective f) (hI : ∀ d, (I d).Nonempty)
    (hlo : ∀ n x, BddBelow (range (T n x)))
    (hhi : ∀ n x, BddAbove (range (T n x)))
    (hm : ∀ d n, Measurable (supremum (profile T f) (f '' I d) n))
    {b : ℕ → ℕ} (hb : BlockRate b) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hdom : OneSided P (profile T f) (fun d => f '' I d)
      (fun d => profile_regular T f hf (hI d) hlo hhi (hm d)) b) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ d,
      Guarantees (P d) (profile T f) (f '' I d) n (b n) p ε :=
  uniform P (profile T f) (fun d => f '' I d)
    (fun d => profile_regular T f hf (hI d) hlo hhi (hm d)) hb hp0 hp1 hdom

end MathEconLib.Statistics.RomanoShaikh
