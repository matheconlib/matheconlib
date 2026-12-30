/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

public import MathEconLib.Econometrics.CausalInference.PotentialResponse
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Preorder.Chain

/-!
# Compliance restrictions on potential treatments

Let `D : PotentialResponse Z Ω T` give the treatment that each type `ω` receives under each
instrument value `z`. Monotonicity assumptions in the instrumental-variables literature say that
some change of the instrument does not move types in opposite directions. They differ in three
choices, which are explicit arguments here:

* the instrument contrasts to which the assumption applies, a relation `E : Z → Z → Prop`;
* the treatment events whose crossings are restricted, an indexed family `A : ι → Set T`;
* the types to which it applies, a set `S : Set Ω`, such as the types of positive probability.

The events may overlap, repeat, and leave part of `T` uncovered. In
`MathEconLib.Econometrics.CausalInference.GrossFlow`, counting switches uses the partition into
fibers of a map `q : T → C`. The single-event flow identities there also apply to overlapping
events, such as two thresholds of a dose.

`NoExit` is the primitive: no type in `S` leaves an event when the instrument changes from `z` to
`z'`. That no type enters it is `NoExit` with `z` and `z'` exchanged. `EventwiseMonotone` asks for
one direction common to all types for each contrast and event. `UniformlyMonotone` asks for one
direction common to all types and all events for each contrast. It is uniform over events, not over
contrasts. It is the stronger of the two, and it corresponds to monotonicity of an ordered
treatment. Over singleton events it rules out every switch, so unordered treatments need the
eventwise version.

These are restrictions on treatment responses alone. They do not include instrument independence,
exclusion, or relevance, and they hold when nobody responds to the instrument.

The type space can be arbitrary, but the set `S` is fixed before the contrasts. With a general law
of types and uncountably many contrasts, a restriction that holds almost surely at each contrast
separately need not hold on one set of types of full measure for all contrasts.

## Main definitions

* `PotentialResponse.NoExit`: No type leaves an event at an instrument contrast.
* `PotentialResponse.EventwiseMonotone`: Each event has a direction common to all types.
* `PotentialResponse.UniformlyMonotone`: All events share a direction common to all types.

## Main statements

* `PotentialResponse.noExit_or_noExit_iff`: A common direction means that no type enters the event
  while another leaves it.
* `PotentialResponse.eventwiseMonotone_top_iff_isChain`: Over all contrasts, eventwise monotonicity
  says that the sets of instrument values assigning types to an event are nested across types.
* `PotentialResponse.eventwiseMonotone_of_forall_eq`: If all types receive the same treatment at a
  reference instrument value, every event has a direction at each contrast with that value.
* `PotentialResponse.uniformlyMonotone_singleton_iff`: Uniform monotonicity over singleton events
  means that no type switches treatment.
* `PotentialResponse.eventwiseMonotone_preimage_iff`: Restricting events pulled back along a
  coarsening is the same as restricting the coarsened treatment.
* `PotentialResponse.forall_noExit_Ici_iff`: No exit from any upper threshold event means that every
  type's treatment weakly increases.
* `PotentialResponse.uniformlyMonotone_Ici_iff`: Uniform monotonicity over upper threshold events is
  a common direction of change in the ordered treatment.
* `PotentialResponse.eventwiseMonotone_singleton_bool_iff`: For a binary treatment, only the event
  of being treated matters.

## Correspondence with the literature

| Assumption | Events | Contrasts | Predicate |
| --- | --- | --- | --- |
| Imbens and Angrist (1994), Condition 2 | `{true}` | all pairs | `EventwiseMonotone` |
| Angrist and Imbens (1995) | `Set.Ici t` | relevant pairs | `UniformlyMonotone` |
| Heckman and Pinto (2018), Assumption A-3 | `{t}` | all pairs | `EventwiseMonotone` |
| Mogstad et al. (2021), Assumption PM | `{true}` | one component changes | `EventwiseMonotone` |
| Goff (2024), vector monotonicity | `{true}` | componentwise increases | `NoExit` |

The relation `E` selects contrasts in the instrument domain `𝒵` specified by each model. This domain
need not coincide with the support of the observed instrument. Mogstad et al. allow the support to
be a proper subset of `𝒵`, and Goff separates conceivable instrument values from those with positive
probability. With several instruments, `𝒵` also need not be a product. For Assumption PM, both
values lie in `𝒵` and the other components are held fixed. With two instruments, this is
`fun z z' ↦ z ∈ 𝒵 ∧ z' ∈ 𝒵 ∧ (z.1 = z'.1 ∨ z.2 = z'.2)`. The domain matters, because an assumption
can hold over the support and fail over a larger domain. Responses outside `𝒵` are not restricted.

Recovering directions from observed shares additionally requires the identifying assumptions and
positive probability of the relevant instrument values.

The contrasts separate the first and fourth rows, which use the same events and the same predicate.
In the last row, the contrasts are the componentwise comparisons in `𝒵`, after an order is chosen
for each instrument component. The orders are chosen once for all contrasts. They are assumed to
exist and need not be known in advance, so the full assumption asserts `NoExit` for some choice of
orders. With the standard order of the real numbers on each component, the condition is Assumption
AM of Mogstad et al.

A prescribed direction, such as the absence of defiers, is `NoExit` itself. The sources state their
assumptions for the population; whether that means every type or almost every type is the choice of
`S` here.

## References

Guido W. Imbens and Joshua D. Angrist (1994), *Identification and Estimation of Local Average
Treatment Effects*, *Econometrica* **62**(2), 467–475.
[DOI: 10.2307/2951620](https://doi.org/10.2307/2951620).

Joshua D. Angrist and Guido W. Imbens (1995), *Two-Stage Least Squares Estimation of Average Causal
Effects in Models with Variable Treatment Intensity*, *Journal of the American Statistical
Association* **90**(430), 431–442.
[DOI: 10.1080/01621459.1995.10476535](https://doi.org/10.1080/01621459.1995.10476535).

James J. Heckman and Rodrigo Pinto (2018), *Unordered Monotonicity*, *Econometrica* **86**(1), 1–35.
[DOI: 10.3982/ECTA13777](https://doi.org/10.3982/ECTA13777).

Magne Mogstad, Alexander Torgovitsky, and Christopher R. Walters (2021), *The Causal Interpretation
of Two-Stage Least Squares with Multiple Instrumental Variables*, *American Economic Review*
**111**(11), 3663–3698. [DOI: 10.1257/aer.20190221](https://doi.org/10.1257/aer.20190221).

Leonard Goff (2024), *A Vector Monotonicity Assumption for Multiple Instruments*, *Journal of
Econometrics* **241**(1), 105735.
[DOI: 10.1016/j.jeconom.2024.105735](https://doi.org/10.1016/j.jeconom.2024.105735).
-/

@[expose] public section

namespace MathEconLib.CausalInference

namespace PotentialResponse

variable {Z Ω T C ι κ : Type*}

/-- No type in `S` leaves the treatment event `A` when the instrument changes from `z` to `z'`.
Exchanging `z` and `z'` says that no type in `S` enters `A`. -/
def NoExit (D : PotentialResponse Z Ω T) (S : Set Ω) (A : Set T) (z z' : Z) : Prop :=
  ∀ ω ∈ S, D z ω ∈ A → D z' ω ∈ A

/-- For each instrument contrast in `E` and each event `A i`, either no type in `S` leaves the event
or no type in `S` enters it. The direction may depend on the contrast and on the event. -/
def EventwiseMonotone (D : PotentialResponse Z Ω T) (S : Set Ω) (E : Z → Z → Prop)
    (A : ι → Set T) : Prop :=
  ∀ ⦃z z'⦄, E z z' → ∀ i, NoExit D S (A i) z z' ∨ NoExit D S (A i) z' z

/-- One direction across events for each fixed contrast: for each instrument contrast in `E`, either
no type in `S` leaves any event `A i`, or no type in `S` enters any of them. The direction may
differ between contrasts. -/
def UniformlyMonotone (D : PotentialResponse Z Ω T) (S : Set Ω) (E : Z → Z → Prop)
    (A : ι → Set T) : Prop :=
  ∀ ⦃z z'⦄, E z z' → (∀ i, NoExit D S (A i) z z') ∨ ∀ i, NoExit D S (A i) z' z

variable {D : PotentialResponse Z Ω T} {S S' : Set Ω} {E E' : Z → Z → Prop} {A : ι → Set T}
  {z z' : Z}

/-! ### Basic properties -/

theorem NoExit.refl (D : PotentialResponse Z Ω T) (S : Set Ω) (B : Set T) (z : Z) :
    NoExit D S B z z :=
  fun _ _ h ↦ h

theorem NoExit.trans {B : Set T} {z'' : Z} (h : NoExit D S B z z') (h' : NoExit D S B z' z'') :
    NoExit D S B z z'' :=
  fun ω hω hz ↦ h' ω hω (h ω hω hz)

theorem NoExit.mono {B : Set T} (hS : S' ⊆ S) (h : NoExit D S B z z') : NoExit D S' B z z' :=
  fun ω hω ↦ h ω (hS hω)

/-- No type leaves the complement of an event exactly when no type enters the event. -/
theorem noExit_compl_iff {B : Set T} : NoExit D S Bᶜ z z' ↔ NoExit D S B z' z :=
  forall₂_congr fun _ _ ↦ not_imp_not

/-- The types share a direction at an event exactly when no type enters it while another leaves. -/
theorem noExit_or_noExit_iff {B : Set T} :
    NoExit D S B z z' ∨ NoExit D S B z' z ↔
      ¬ ((∃ ω ∈ S, D z ω ∉ B ∧ D z' ω ∈ B) ∧ ∃ ω ∈ S, D z ω ∈ B ∧ D z' ω ∉ B) := by
  simp only [NoExit]
  grind

theorem UniformlyMonotone.eventwiseMonotone (h : UniformlyMonotone D S E A) :
    EventwiseMonotone D S E A :=
  fun _ _ hE i ↦ (h hE).imp (· i) (· i)

theorem EventwiseMonotone.mono (hS : S' ⊆ S) (hE : ∀ z z', E' z z' → E z z')
    (h : EventwiseMonotone D S E A) : EventwiseMonotone D S' E' A :=
  fun z z' hz i ↦ (h (hE z z' hz) i).imp (.mono hS) (.mono hS)

theorem UniformlyMonotone.mono (hS : S' ⊆ S) (hE : ∀ z z', E' z z' → E z z')
    (h : UniformlyMonotone D S E A) : UniformlyMonotone D S' E' A :=
  fun z z' hz ↦ (h (hE z z' hz)).imp (fun h i ↦ (h i).mono hS) fun h i ↦ (h i).mono hS

/-- Eventwise monotonicity passes to a subfamily or a reindexing of the events. -/
theorem EventwiseMonotone.comp (h : EventwiseMonotone D S E A) (f : κ → ι) :
    EventwiseMonotone D S E (A ∘ f) :=
  fun _ _ hE k ↦ h hE (f k)

/-- Uniform monotonicity passes to a subfamily or a reindexing of the events. -/
theorem UniformlyMonotone.comp (h : UniformlyMonotone D S E A) (f : κ → ι) :
    UniformlyMonotone D S E (A ∘ f) :=
  fun _ _ hE ↦ (h hE).imp (fun h k ↦ h (f k)) fun h k ↦ h (f k)

/-- Over all contrasts, eventwise monotonicity says that, for each event, the sets of instrument
values that assign the types in `S` to the event are nested. For the single event of being treated,
with `Z` the specified instrument domain, this is Proposition 1 of Mogstad, Torgovitsky, and Walters
(2021). -/
theorem eventwiseMonotone_top_iff_isChain :
    EventwiseMonotone D S (fun _ _ ↦ True) A ↔
      ∀ i, IsChain (· ⊆ ·) ((fun ω ↦ {z | D z ω ∈ A i}) '' S) := by
  constructor
  · rintro h i _ ⟨ω, hω, rfl⟩ _ ⟨ω', hω', rfl⟩ -
    by_contra hne
    simp only [not_or, Set.not_subset, Set.mem_ofPred_eq] at hne
    obtain ⟨⟨z, hz, hz'⟩, w, hw, hw'⟩ := hne
    rcases h (z := z) (z' := w) trivial i with h | h
    · exact hw' (h ω hω hz)
    · exact hz' (h ω' hω' hw)
  · intro h z z' _ i
    rw [noExit_or_noExit_iff]
    rintro ⟨⟨ω, hω, h₁, h₂⟩, ω', hω', h₃, h₄⟩
    rcases (h i).total (Set.mem_image_of_mem _ hω) (Set.mem_image_of_mem _ hω') with hs | hs
    · exact h₄ (hs h₂)
    · exact h₁ (hs h₃)

/-- If all types in `S` receive the same treatment `t₀` at the reference value `z₀`, every event has
a common direction at each contrast with `z₀`. An event that contains `t₀` can only be left, and any
other event can only be entered. An example is a control arm with no access to any active treatment.
Contrasts between two other instrument values are not restricted, and the direction can differ
between events. -/
theorem eventwiseMonotone_of_forall_eq {z₀ : Z} {t₀ : T} (h : ∀ ω ∈ S, D z₀ ω = t₀) :
    EventwiseMonotone D S (fun z _ ↦ z = z₀) A := by
  rintro z z' rfl i
  by_cases ht : t₀ ∈ A i
  · exact .inr fun ω hω _ ↦ (h ω hω).symm ▸ ht
  · exact .inl fun ω hω hz ↦ absurd (h ω hω ▸ hz) ht

/-- Uniform monotonicity over singleton events rules out every switch: whichever direction holds,
each type receives the same treatment at both instrument values. Unordered monotonicity is therefore
the eventwise version. -/
theorem uniformlyMonotone_singleton_iff :
    UniformlyMonotone D S E (fun t ↦ {t}) ↔ ∀ ⦃z z'⦄, E z z' → ∀ ω ∈ S, D z ω = D z' ω := by
  constructor
  · intro h z z' hE ω hω
    rcases h hE with h | h
    · exact (h (D z ω) ω hω rfl).symm
    · exact h (D z' ω) ω hω rfl
  · exact fun h z z' hE ↦ .inl fun t ω hω ht ↦ (h hE ω hω).symm.trans ht

/-! ### Coarsened treatments -/

/-- Restricting events pulled back along `q` is the same as restricting the coarsened treatment
`q ∘ D z`. With `B c = {c}`, the events are the fibers of `q`, that is, the cells of a partition of
the treatments. This does not say that monotonicity for one partition implies it for a coarser or
finer one, which is false in both directions. -/
theorem eventwiseMonotone_preimage_iff (q : T → C) (B : ι → Set C) :
    EventwiseMonotone D S E (fun i ↦ q ⁻¹' B i) ↔
      EventwiseMonotone (fun z ω ↦ q (D z ω)) S E B :=
  Iff.rfl

/-- The analogue of `eventwiseMonotone_preimage_iff` for uniform monotonicity. -/
theorem uniformlyMonotone_preimage_iff (q : T → C) (B : ι → Set C) :
    UniformlyMonotone D S E (fun i ↦ q ⁻¹' B i) ↔
      UniformlyMonotone (fun z ω ↦ q (D z ω)) S E B :=
  Iff.rfl

/-! ### Ordered treatments -/

section Preorder

variable [Preorder T]

/-- No type leaves any upper threshold event exactly when every type's treatment weakly increases.
The treatment may be discrete or continuous. -/
theorem forall_noExit_Ici_iff :
    (∀ t, NoExit D S (Set.Ici t) z z') ↔ ∀ ω ∈ S, D z ω ≤ D z' ω :=
  ⟨fun h ω hω ↦ h (D z ω) ω hω le_rfl, fun h _ ω hω ht ↦ le_trans ht (h ω hω)⟩

/-- Uniform monotonicity over upper threshold events says that, at each contrast, the treatments of
all types weakly increase or the treatments of all types weakly decrease. `EventwiseMonotone` is not
enough: with types moving `0 → 1` and `3 → 2`, every threshold has a common direction. -/
theorem uniformlyMonotone_Ici_iff :
    UniformlyMonotone D S E Set.Ici ↔
      ∀ ⦃z z'⦄, E z z' → (∀ ω ∈ S, D z ω ≤ D z' ω) ∨ ∀ ω ∈ S, D z' ω ≤ D z ω := by
  simp only [UniformlyMonotone, forall_noExit_Ici_iff]

/-- With an ordered instrument, no exit from any upper threshold event as the instrument increases
says that every type's treatment is monotone in the instrument. -/
theorem forall_le_noExit_Ici_iff_monotone [Preorder Z] :
    (∀ ⦃z z'⦄, z ≤ z' → ∀ t, NoExit D S (Set.Ici t) z z') ↔
      ∀ ω ∈ S, Monotone fun z ↦ D z ω := by
  simp only [forall_noExit_Ici_iff]
  exact ⟨fun h ω hω _ _ hz ↦ h hz ω hω, fun h _ _ hz ω hω ↦ h ω hω hz⟩

end Preorder

/-! ### Binary treatments -/

section Bool

variable {D : PotentialResponse Z Ω Bool}

/-- For a binary treatment, eventwise monotonicity over both treatment values reduces to the event
of being treated. The prescribed direction `NoExit D S {true} z z'` rules out defiers. -/
theorem eventwiseMonotone_singleton_bool_iff :
    EventwiseMonotone D S E (fun b ↦ {b}) ↔
      ∀ ⦃z z'⦄, E z z' → NoExit D S {true} z z' ∨ NoExit D S {true} z' z := by
  have h (z z' : Z) : NoExit D S {false} z z' ↔ NoExit D S {true} z' z := by
    simp only [NoExit, Set.mem_singleton_iff]
    exact forall₂_congr fun ω _ ↦ by cases D z ω <;> cases D z' ω <;> decide
  simp only [EventwiseMonotone, Bool.forall_bool, h]
  exact forall₃_congr fun _ _ _ ↦ by tauto

/-- For a binary treatment, unordered monotonicity and a common direction in the order
`false ≤ true` are the same assumption. -/
theorem eventwiseMonotone_singleton_bool_iff_uniformlyMonotone_Ici :
    EventwiseMonotone D S E (fun b ↦ {b}) ↔ UniformlyMonotone D S E Set.Ici := by
  rw [eventwiseMonotone_singleton_bool_iff, uniformlyMonotone_Ici_iff]
  simp only [NoExit, Set.mem_singleton_iff, Bool.le_iff_imp]

end Bool

end PotentialResponse

end MathEconLib.CausalInference
