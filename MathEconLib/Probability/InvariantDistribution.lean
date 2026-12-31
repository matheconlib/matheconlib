/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ForMathlib.SchauderCompactImage
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Invariant distributions for Markov kernels via compact-image Schauder

Client theorem for the compact-image form of Schauder's fixed point theorem
(`MathEconLib/ForMathlib/SchauderCompactImage.lean`, an additive follow-up under
MathEconLib issue #191): an invariant distribution for a Markov kernel on a state space
that is **not** assumed compact.

The classical Krylov–Bogoliubov route to invariant measures needs compactness of the
state space (or of the space of measures). Here compactness is manufactured by a
Lyapunov drift condition instead, and the fixed point is produced by Schauder's theorem
on the image side:

* the carrier `M = {μ : ∫ V dμ ≤ C}` of probability measures with a uniform moment
  bound is genuinely compact in the weak topology, by Prokhorov's theorem, once the
  bound `C` is chosen so that the one-step update `μ ↦ μP` preserves `M`
  (with `C = b / (1 - λ) + V x₀`, the drift `PV ≤ λV + b`, `λ < 1`, propagates the bound);
* the kernel update is continuous by the Feller property;
* probability measures are embedded into the product space `(X →ᵇ ℝ) → ℝ` of test
  functions by `μ ↦ (f ↦ ∫ f dμ)`, a genuine real locally convex TVS. The compact
  carrier maps homeomorphically onto a compact convex subset, the update is conjugated
  through the embedding, Schauder's theorem in the product space gives a fixed point,
  and the fixed point pulls back to an invariant probability measure.

## Convexity separation

No real vector-space structure is manufactured on measures: at the pinned Mathlib
revision, finite measures form only an `ℝ≥0`-module, and the weak topology on
`ProbabilityMeasure` is not a real vector topology. Accordingly, convexity on the
measure side is proved only in the native mixture sense — `ℝ≥0` weights summing to
one, which Mathlib supports natively — and every real vector-space operation lives on
the test-function product side. The embedding transports mixtures to genuine real
convex combinations because its coordinates are integrals, which are linear in the
mixture weights (`ProbabilityMeasure.evalEmbedding` and the convexity step of
`ProbabilityMeasure.exists_invariant_of_feller_drift`).

## Provenance

The compact-image formulation of Schauder's theorem was prompted by its use in
Hellerman–Xu, *Existential Modular Bootstrap* (arXiv:2612.49072), where the domain of
the compensation map is provably not norm-compact but its image is. No donor code was
consulted (the donor repository carries no blanket license); the proof route here —
Prokhorov compactness of a drift carrier plus the test-function embedding — is
independent. The route deliberately avoids Mazur's theorem: the carrier is genuinely
compact before any convex hull is taken, so no completeness hypothesis on a hull is
needed (see the completeness correction in `SchauderCompactImage.lean`).
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BoundedContinuousFunction NNReal ENNReal

@[expose] public section

namespace ProbabilityTheory

section BindProbabilityMeasure

variable {X : Type*} [MeasurableSpace X]

/-- One step of a Markov kernel applied to a probability measure:
`κ.bindProbabilityMeasure μ` is the distribution of the next state when the current
state is distributed as `μ`. This is the measure-level bind `μ.bind κ`, packaged as a
probability measure (a Markov kernel preserves total mass one). -/
noncomputable def Kernel.bindProbabilityMeasure (κ : Kernel X X) [IsMarkovKernel κ]
    (μ : ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨(μ : Measure X).bind κ, by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable κ)]
    simp⟩

@[simp]
theorem Kernel.coe_bindProbabilityMeasure (κ : Kernel X X) [IsMarkovKernel κ]
    (μ : ProbabilityMeasure X) :
    ((κ.bindProbabilityMeasure μ : ProbabilityMeasure X) : Measure X)
      = (μ : Measure X).bind κ :=
  rfl

end BindProbabilityMeasure

section IntegralBindProbabilityMeasure

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]

/-- The Bochner integral of a bounded continuous function over one kernel step is the
integral of the kernel-averaged function: `∫ f d(μP) = ∫ (∫ f(y) P(x, dy)) dμ(x)`.
(At the pinned revision there is no Bochner `integral_bind`; this is proved through
the composition product `μ ⊗ₘ κ` and its second marginal.) -/
theorem Kernel.integral_bindProbabilityMeasure (κ : Kernel X X) [IsMarkovKernel κ]
    (μ : ProbabilityMeasure X) (f : X →ᵇ ℝ) :
    ∫ y, f y ∂((κ.bindProbabilityMeasure μ : ProbabilityMeasure X) : Measure X)
      = ∫ x, ∫ y, f y ∂(κ x) ∂(μ : Measure X) := by
  rw [Kernel.coe_bindProbabilityMeasure, ← Measure.snd_compProd]
  have hInt : Integrable (fun z : X × X => f z.2) ((μ : Measure X) ⊗ₘ κ) :=
    Integrable.of_bound (f.measurable.comp measurable_snd).aestronglyMeasurable ‖f‖
      (Filter.Eventually.of_forall fun z => f.norm_coe_le_norm z.2)
  have hmap : ∫ y, f y ∂(((μ : Measure X) ⊗ₘ κ).snd)
      = ∫ z, f z.2 ∂((μ : Measure X) ⊗ₘ κ) := by
    change ∫ y, f y ∂(((μ : Measure X) ⊗ₘ κ).map Prod.snd) = _
    rw [integral_map measurable_snd.aemeasurable]
    exact (f.continuous.measurable).aestronglyMeasurable
  rw [hmap, Measure.integral_compProd hInt]

/-- Under the Feller property — the kernel averages every bounded continuous function
to a bounded continuous function — the one-step update `μ ↦ μP` is continuous in the
weak topology on probability measures. -/
theorem Kernel.continuous_bindProbabilityMeasure (κ : Kernel X X) [IsMarkovKernel κ]
    (hFeller : ∀ f : X →ᵇ ℝ, ∃ g : X →ᵇ ℝ, ∀ x, g x = ∫ y, f y ∂(κ x)) :
    Continuous (κ.bindProbabilityMeasure) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro f
  obtain ⟨g, hg⟩ := hFeller f
  have hfun : (fun μ : ProbabilityMeasure X => ∫ y, f y ∂((κ.bindProbabilityMeasure μ :
        ProbabilityMeasure X) : Measure X))
      = (fun μ : ProbabilityMeasure X => ∫ x, g x ∂(μ : Measure X)) := by
    funext μ
    rw [κ.integral_bindProbabilityMeasure μ f]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => (hg x).symm
  rw [hfun]
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction g

end IntegralBindProbabilityMeasure

end ProbabilityTheory

namespace MeasureTheory

section DriftCarrier

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]

/-- The **drift carrier**: the probability measures whose `V`-moment is at most `C`.
For a Lyapunov function `V` and the constant `C = b / (1 - λ) + V x₀` built from a
drift condition `PV ≤ λV + b`, this carrier is preserved by the kernel update and
compact in the weak topology (Prokhorov), which is what makes the compact-image
Schauder argument run. Membership is a single `ℝ≥0∞`-valued moment bound; no
vector-space structure on measures is involved. -/
def ProbabilityMeasure.driftCarrier (V : X → ℝ≥0∞) (C : ℝ≥0∞) :
    Set (ProbabilityMeasure X) :=
  {μ | ∫⁻ x, V x ∂(μ : Measure X) ≤ C}

/-- The **evaluation embedding** of probability measures into the product space of
test functions, `μ ↦ (f ↦ ∫ f dμ)`. The codomain `(X →ᵇ ℝ) → ℝ` is a genuine real
locally convex TVS, unlike the space of measures itself; this is where the real
convex combinations of the Schauder argument live. -/
noncomputable def ProbabilityMeasure.evalEmbedding (μ : ProbabilityMeasure X) :
    (X →ᵇ ℝ) → ℝ :=
  fun f => ∫ x, f x ∂(μ : Measure X)

/-- The evaluation embedding is continuous for the weak topology on probability
measures and the product topology on test-function evaluations. -/
theorem ProbabilityMeasure.continuous_evalEmbedding :
    Continuous (ProbabilityMeasure.evalEmbedding :
      ProbabilityMeasure X → (X →ᵇ ℝ) → ℝ) := by
  rw [continuous_pi_iff]
  intro f
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction f

end DriftCarrier

section EvalEmbeddingInjective

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  [TopologicalSpace.PseudoMetrizableSpace X]

/-- The evaluation embedding is injective: a finite Borel measure on a
pseudometrizable space is determined by the integrals of all bounded continuous
functions. -/
theorem ProbabilityMeasure.injective_evalEmbedding :
    Function.Injective (ProbabilityMeasure.evalEmbedding :
      ProbabilityMeasure X → (X →ᵇ ℝ) → ℝ) := by
  intro μ ν h
  apply ProbabilityMeasure.toMeasure_injective
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure (fun f => congrFun h f)

end EvalEmbeddingInjective

section Tightness

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]

/-- The coerced measure set of a drift carrier is tight: if the sublevel sets of `V`
are compact, then for every `ε > 0` the single sublevel set `{x | V x ≤ ε⁻¹ (C + 1)}`
captures all but `ε` of every measure in the carrier, by Markov's inequality applied
to the uniform moment bound. This is the Prokhorov input for compactness of the
carrier's closure. -/
theorem ProbabilityMeasure.isTightMeasureSet_driftCarrier {V : X → ℝ≥0∞}
    (hV : Measurable V) (hVcoer : ∀ r : ℝ≥0∞, IsCompact {x | V x ≤ r})
    {C : ℝ≥0∞} (hC : C ≠ ∞) :
    IsTightMeasureSet {x | ∃ μ ∈ ProbabilityMeasure.driftCarrier V C,
      (μ : Measure X) = x} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  rcases eq_or_ne ε ∞ with rfl | hεtop
  · exact ⟨{x | V x ≤ 0}, hVcoer 0, fun ν _ => le_top⟩
  · -- Choose `r := ε⁻¹ * (C + 1)`, so that `C ≤ ε * r` and `0 < r < ∞`.
    set r : ℝ≥0∞ := ε⁻¹ * (C + 1) with hr
    have hr0 : r ≠ 0 := by
      rw [hr]
      exact mul_ne_zero (ENNReal.inv_ne_zero.mpr hεtop)
        (fun h => one_ne_zero (add_eq_zero.mp h).2)
    have hrfin : r ≠ ∞ := by
      rw [hr]
      exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ne_of_gt hε))
        (ENNReal.add_ne_top.mpr ⟨hC, ENNReal.one_ne_top⟩)
    have hCr : C ≤ ε * r := by
      rw [hr, ← mul_assoc, ENNReal.mul_inv_cancel (ne_of_gt hε) hεtop, one_mul]
      exact le_self_add
    refine ⟨{x | V x ≤ r}, hVcoer r, ?_⟩
    rintro ν ⟨μ, hμ, rfl⟩
    have hμ' : ∫⁻ x, V x ∂(μ : Measure X) ≤ C := hμ
    have hset : {x | V x ≤ r}ᶜ ⊆ {x | r ≤ V x} := by
      intro x hx
      have hx' : ¬ V x ≤ r := hx
      exact (not_le.mp hx').le
    calc (μ : Measure X) {x | V x ≤ r}ᶜ
        ≤ (μ : Measure X) {x | r ≤ V x} := measure_mono hset
      _ ≤ (∫⁻ x, V x ∂(μ : Measure X)) / r :=
          meas_ge_le_lintegral_div hV.aemeasurable hr0 hrfin
      _ ≤ C / r := by gcongr
      _ ≤ ε := (ENNReal.div_le_iff_le_mul (Or.inl hr0) (Or.inl hrfin)).mpr hCr

end Tightness

section InvariantDistribution

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [T2Space X] [BorelSpace X]
  [TopologicalSpace.PseudoMetrizableSpace X]
  {κ : Kernel X X} [ProbabilityTheory.IsMarkovKernel κ]

/-- **Invariant distribution for a Feller Markov kernel with a Lyapunov drift
condition (THEOREM).**

Let `κ` be a Markov kernel on a Hausdorff pseudometrizable Borel space `X`, Feller in
the sense that it averages every bounded continuous function to a bounded continuous
function. Let `V : X → ℝ≥0∞` be measurable with compact sublevel sets, satisfying the
drift condition `∫ V(y) κ(x, dy) ≤ λ • V x + b` for some `λ < 1` and `b`, and suppose
`V x₀ < ∞` for some basepoint `x₀`. Then `κ` has an invariant probability measure.

The proof is the compact-image Schauder argument: the drift carrier
`{μ : ∫ V dμ ≤ b / (1 - λ) + V x₀}` is preserved by the update (the drift propagates
the moment bound, with equality in the constant by the fixed-point identity
`λ • (b / (1 - λ)) + b = b / (1 - λ)`), its closure is compact by Prokhorov, and the
fixed point is produced in the test-function product space through the evaluation
embedding and pulled back. Convexity of the embedded carrier is proved from native
`ℝ≥0` mixtures of measures, transported by the embedding (see the file introduction
on convexity separation). -/
theorem ProbabilityMeasure.exists_invariant_of_feller_drift
    {V : X → ℝ≥0∞} (hV : Measurable V)
    (hVcoer : ∀ r : ℝ≥0∞, IsCompact {x | V x ≤ r})
    {lam b : ℝ≥0} (hlam : lam < 1)
    (hFeller : ∀ f : X →ᵇ ℝ, ∃ g : X →ᵇ ℝ, ∀ x, g x = ∫ y, f y ∂(κ x))
    (hdrift : ∀ x, ∫⁻ y, V y ∂(κ x) ≤ (lam : ℝ≥0∞) * V x + (b : ℝ≥0∞))
    (x₀ : X) (hx₀ : V x₀ ≠ ∞) :
    ∃ μ : ProbabilityMeasure X, Kernel.Invariant κ (μ : Measure X) := by
  -- The drift constant: `A = b / (1 - λ)` in `ℝ≥0∞`, and the carrier bound `C = A + V x₀`.
  set A : ℝ≥0∞ := ((b / (1 - lam) : ℝ≥0) : ℝ≥0∞) with hAdef
  set C : ℝ≥0∞ := A + V x₀ with hCdef
  have hCfin : C ≠ ∞ := by
    rw [hCdef, hAdef]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, hx₀⟩
  have hAid : (lam : ℝ≥0∞) * A + (b : ℝ≥0∞) = A := by
    rw [hAdef, ← ENNReal.coe_mul, ← ENNReal.coe_add]
    congr 1
    have h1 : (1 : ℝ≥0) - lam ≠ 0 := ne_of_gt (tsub_pos_iff_lt.mpr hlam)
    field_simp
    rw [add_tsub_cancel_of_le hlam.le, mul_one]
  have hlamle : (lam : ℝ≥0∞) ≤ 1 := by
    rw [← ENNReal.coe_one]
    exact ENNReal.coe_le_coe.mpr hlam.le
  -- The carrier is nonempty: the Dirac mass at the basepoint lies in it.
  have hMne : (ProbabilityMeasure.driftCarrier V C).Nonempty := by
    refine ⟨⟨Measure.dirac x₀, Measure.dirac.isProbabilityMeasure⟩, ?_⟩
    change ∫⁻ x, V x ∂(Measure.dirac x₀) ≤ C
    rw [lintegral_dirac, hCdef, add_comm A (V x₀)]
    exact le_add_of_nonneg_right zero_le
  -- The update is continuous (Feller).
  have hTcont : Continuous (Kernel.bindProbabilityMeasure κ) :=
    Kernel.continuous_bindProbabilityMeasure κ hFeller
  -- The update preserves the carrier: the drift propagates the moment bound.
  have hmaps : Set.MapsTo (Kernel.bindProbabilityMeasure κ)
      (ProbabilityMeasure.driftCarrier V C) (ProbabilityMeasure.driftCarrier V C) := by
    intro μ hμ
    have hμ' : ∫⁻ x, V x ∂(μ : Measure X) ≤ C := hμ
    change ∫⁻ x, V x ∂((Kernel.bindProbabilityMeasure κ μ : ProbabilityMeasure X) :
      Measure X) ≤ C
    rw [Kernel.coe_bindProbabilityMeasure,
      Measure.lintegral_bind (Kernel.aemeasurable κ) hV.aemeasurable]
    calc ∫⁻ x, ∫⁻ y, V y ∂(κ x) ∂(μ : Measure X)
        ≤ ∫⁻ x, ((lam : ℝ≥0∞) * V x + (b : ℝ≥0∞)) ∂(μ : Measure X) :=
          lintegral_mono_ae (Filter.Eventually.of_forall hdrift)
      _ = (lam : ℝ≥0∞) * (∫⁻ x, V x ∂(μ : Measure X)) + (b : ℝ≥0∞) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hV,
            lintegral_const, measure_univ, mul_one]
      _ ≤ (lam : ℝ≥0∞) * C + (b : ℝ≥0∞) :=
          add_le_add_left (mul_le_mul' le_rfl hμ') _
      _ ≤ C := by
          calc (lam : ℝ≥0∞) * C + (b : ℝ≥0∞)
              = ((lam : ℝ≥0∞) * A + (b : ℝ≥0∞)) + (lam : ℝ≥0∞) * V x₀ := by
                rw [hCdef]; ring
            _ = A + (lam : ℝ≥0∞) * V x₀ := by rw [hAid]
            _ ≤ A + V x₀ :=
                add_le_add_right ((mul_le_mul' hlamle le_rfl).trans_eq (one_mul _)) _
            _ = C := hCdef.symm
  -- The closure `K` of the carrier is compact, by Prokhorov.
  have hK : IsCompact (closure (ProbabilityMeasure.driftCarrier V C)) :=
    isCompact_closure_of_isTightMeasureSet
      (ProbabilityMeasure.isTightMeasureSet_driftCarrier hV hVcoer hCfin)
  -- The update preserves `K`: it preserves the carrier and is continuous.
  have hTK : Set.MapsTo (Kernel.bindProbabilityMeasure κ)
      (closure (ProbabilityMeasure.driftCarrier V C))
      (closure (ProbabilityMeasure.driftCarrier V C)) := by
    have hsub : closure (ProbabilityMeasure.driftCarrier V C) ⊆
        (Kernel.bindProbabilityMeasure κ) ⁻¹'
          (closure (ProbabilityMeasure.driftCarrier V C)) :=
      closure_minimal (fun μ hμ => subset_closure (hmaps hμ))
        (isClosed_closure.preimage hTcont)
    intro μ hμ
    exact hsub hμ
  -- The embedded carrier: compact, and equal to the closure of the embedded carrier.
  have heK : IsCompact (ProbabilityMeasure.evalEmbedding ''
      closure (ProbabilityMeasure.driftCarrier V C)) :=
    hK.image ProbabilityMeasure.continuous_evalEmbedding
  have heKM : ProbabilityMeasure.evalEmbedding ''
        closure (ProbabilityMeasure.driftCarrier V C)
      = closure (ProbabilityMeasure.evalEmbedding ''
          (ProbabilityMeasure.driftCarrier V C)) := by
    apply Subset.antisymm
    · exact image_closure_subset_closure_image
        ProbabilityMeasure.continuous_evalEmbedding
    · exact closure_minimal (image_mono subset_closure) heK.isClosed
  -- Convexity of the embedded carrier, from native `ℝ≥0` mixtures of measures.
  have hconvM : Convex ℝ (ProbabilityMeasure.evalEmbedding ''
      (ProbabilityMeasure.driftCarrier V C)) := by
    intro p hp q hq a b ha hb hab
    obtain ⟨μ₁, hμ₁, rfl⟩ := hp
    obtain ⟨μ₂, hμ₂, rfl⟩ := hq
    have hμ₁' : ∫⁻ x, V x ∂(μ₁ : Measure X) ≤ C := hμ₁
    have hμ₂' : ∫⁻ x, V x ∂(μ₂ : Measure X) ≤ C := hμ₂
    -- The mixture weights, in `ℝ≥0`: this is the only convexity used on measures.
    set a₀ : ℝ≥0 := a.toNNReal with ha₀def
    set b₀ : ℝ≥0 := b.toNNReal with hb₀def
    have hsum₀ : a₀ + b₀ = 1 := by
      rw [ha₀def, hb₀def, ← Real.toNNReal_add ha hb, hab, Real.toNNReal_one]
    have hsum : (a₀ : ℝ≥0∞) + (b₀ : ℝ≥0∞) = 1 := by
      rw [← ENNReal.coe_add, hsum₀, ENNReal.coe_one]
    set mix : ProbabilityMeasure X :=
      ⟨(a₀ : ℝ≥0∞) • (μ₁ : Measure X) + (b₀ : ℝ≥0∞) • (μ₂ : Measure X), by
        constructor
        rw [add_apply, smul_apply, smul_apply,
          measure_univ, measure_univ]
        simpa [smul_eq_mul] using hsum⟩ with hmixdef
    have hmixM : mix ∈ ProbabilityMeasure.driftCarrier V C := by
      change ∫⁻ x, V x ∂((a₀ : ℝ≥0∞) • (μ₁ : Measure X) +
        (b₀ : ℝ≥0∞) • (μ₂ : Measure X)) ≤ C
      calc ∫⁻ x, V x ∂((a₀ : ℝ≥0∞) • (μ₁ : Measure X) +
            (b₀ : ℝ≥0∞) • (μ₂ : Measure X))
          = ∫⁻ x, V x ∂((a₀ : ℝ≥0∞) • (μ₁ : Measure X)) +
            ∫⁻ x, V x ∂((b₀ : ℝ≥0∞) • (μ₂ : Measure X)) :=
            lintegral_add_measure _ _ _
        _ = (a₀ : ℝ≥0∞) * ∫⁻ x, V x ∂(μ₁ : Measure X) +
            (b₀ : ℝ≥0∞) * ∫⁻ x, V x ∂(μ₂ : Measure X) := by
            rw [lintegral_smul_measure, lintegral_smul_measure]
            simp only [smul_eq_mul]
        _ ≤ (a₀ : ℝ≥0∞) * C + (b₀ : ℝ≥0∞) * C :=
            add_le_add (mul_le_mul' le_rfl hμ₁') (mul_le_mul' le_rfl hμ₂')
        _ = C := by rw [← add_mul, hsum, one_mul]
    refine ⟨mix, hmixM, ?_⟩
    -- The embedding transports the mixture to a genuine real convex combination.
    funext f
    have hInt₁ : Integrable f ((a₀ : ℝ≥0∞) • (μ₁ : Measure X)) :=
      Integrable.smul_measure (BoundedContinuousFunction.integrable _ f)
        ENNReal.coe_ne_top
    have hInt₂ : Integrable f ((b₀ : ℝ≥0∞) • (μ₂ : Measure X)) :=
      Integrable.smul_measure (BoundedContinuousFunction.integrable _ f)
        ENNReal.coe_ne_top
    change ∫ x, f x ∂((a₀ : ℝ≥0∞) • (μ₁ : Measure X) + (b₀ : ℝ≥0∞) • (μ₂ : Measure X))
      = (a • ProbabilityMeasure.evalEmbedding μ₁ +
          b • ProbabilityMeasure.evalEmbedding μ₂) f
    calc ∫ x, f x ∂((a₀ : ℝ≥0∞) • (μ₁ : Measure X) + (b₀ : ℝ≥0∞) • (μ₂ : Measure X))
        = ∫ x, f x ∂((a₀ : ℝ≥0∞) • (μ₁ : Measure X)) +
          ∫ x, f x ∂((b₀ : ℝ≥0∞) • (μ₂ : Measure X)) :=
          integral_add_measure hInt₁ hInt₂
      _ = (a₀ : ℝ≥0∞).toReal * ∫ x, f x ∂(μ₁ : Measure X) +
          (b₀ : ℝ≥0∞).toReal * ∫ x, f x ∂(μ₂ : Measure X) := by
          rw [integral_smul_measure, integral_smul_measure]
          simp only [smul_eq_mul]
      _ = a * ∫ x, f x ∂(μ₁ : Measure X) + b * ∫ x, f x ∂(μ₂ : Measure X) := by
          rw [ha₀def, hb₀def, ENNReal.coe_toReal, ENNReal.coe_toReal,
            Real.coe_toNNReal a ha, Real.coe_toNNReal b hb]
      _ = (a • ProbabilityMeasure.evalEmbedding μ₁ +
          b • ProbabilityMeasure.evalEmbedding μ₂) f := by
          simp [ProbabilityMeasure.evalEmbedding, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hconv : Convex ℝ (ProbabilityMeasure.evalEmbedding ''
      closure (ProbabilityMeasure.driftCarrier V C)) := by
    rw [heKM]
    exact hconvM.closure
  have hne : (ProbabilityMeasure.evalEmbedding ''
      closure (ProbabilityMeasure.driftCarrier V C)).Nonempty := by
    obtain ⟨μ, hμ⟩ := hMne
    exact ⟨ProbabilityMeasure.evalEmbedding μ, μ, subset_closure hμ, rfl⟩
  -- The embedding restricts to a homeomorphism `K ≃ₜ e '' K`.
  set ψ : (closure (ProbabilityMeasure.driftCarrier V C)) →
      (ProbabilityMeasure.evalEmbedding '' closure (ProbabilityMeasure.driftCarrier V C)) :=
    fun μ => ⟨ProbabilityMeasure.evalEmbedding μ, μ, μ.prop, rfl⟩ with hψdef
  have hψcont : Continuous ψ := by
    rw [hψdef]
    exact Continuous.subtype_mk
      (ProbabilityMeasure.continuous_evalEmbedding.comp continuous_subtype_val) _
  have hψbij : Function.Bijective ψ := by
    constructor
    · intro a b hab
      apply Subtype.ext
      apply ProbabilityMeasure.injective_evalEmbedding
      exact congrArg Subtype.val hab
    · intro y
      obtain ⟨μ, hμK, hμe⟩ := y.prop
      exact ⟨⟨μ, hμK⟩, Subtype.ext hμe⟩
  set homeo : (closure (ProbabilityMeasure.driftCarrier V C)) ≃ₜ
      (ProbabilityMeasure.evalEmbedding '' closure (ProbabilityMeasure.driftCarrier V C)) :=
    @Continuous.homeoOfEquivCompactToT2 _ _ _ _ (isCompact_iff_compactSpace.mp hK) _
      (Equiv.ofBijective ψ hψbij) hψcont with hhomeodef
  -- Conjugate the update through the homeomorphism and apply Schauder in the product.
  have hScont : Continuous (fun y : (ProbabilityMeasure.evalEmbedding ''
        closure (ProbabilityMeasure.driftCarrier V C)) =>
      homeo ⟨Kernel.bindProbabilityMeasure κ (homeo.symm y).val,
        hTK (homeo.symm y).prop⟩) :=
    homeo.continuous.comp (Continuous.subtype_mk
      (hTcont.comp (continuous_subtype_val.comp homeo.symm.continuous)) _)
  obtain ⟨y, hy⟩ := hScont.exists_fixedPt_of_isConvex_isCompact heK hconv hne
  have hfix : (⟨Kernel.bindProbabilityMeasure κ (homeo.symm y).val,
        hTK (homeo.symm y).prop⟩ :
        (closure (ProbabilityMeasure.driftCarrier V C))) = homeo.symm y := by
    have h := congrArg homeo.symm hy
    rwa [Homeomorph.symm_apply_apply] at h
  have hval : Kernel.bindProbabilityMeasure κ (homeo.symm y).val = (homeo.symm y).val :=
    congrArg Subtype.val hfix
  refine ⟨(homeo.symm y).val, ?_⟩
  change ((homeo.symm y).val : Measure X).bind κ = ((homeo.symm y).val : Measure X)
  rw [← Kernel.coe_bindProbabilityMeasure]
  exact congrArg Subtype.val hval

end InvariantDistribution

end MeasureTheory
