/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
  Ruy Jose Guerra Barretto de Queiroz, Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz, Sven Benson
-/
module

public import MathEconLib.Choice.Value
public import MathEconLib.ForMathlib.Order.StrongSetOrder

/-!
# Monotone comparative statics: the Milgrom–Shannon characterization

An agent chooses an action from a feasible set `S` in a lattice `X`, ranking actions by a
preference `R t` that depends on a parameter `t` in a preordered set `T`. Milgrom and Shannon
(1994, Theorem 4) characterize when the set of maximizers rises in the strong set order whenever
the parameter and the feasible set rise. For complete preferences, such as those given by
real-valued objectives, this happens exactly when every `R t` is quasisupermodular and the family
`R` has the single crossing property. Sufficiency holds for all preferences.

## Main definitions

* `Quasisupermodular R`: if `x` is weakly (strictly) preferred to `x ⊓ y`, then `x ⊔ y` is weakly
  (strictly) preferred to `y`.
* `SingleCrossing R`: for actions `x ≤ y` and parameters `t ≤ t'`, a weak (strict) preference
  for `y` over `x` at `t` persists at `t'`.

## Main statements

* `Quasisupermodular.strongSetLE_maximizers`: the comparison step for two preferences.
* `strongSetLE_maximizers`: sufficiency, for possibly incomplete preferences.
* `quasisupermodular_of_strongSetLE_maximizers`, `singleCrossing_of_strongSetLE_maximizers`:
  necessity, for complete preferences.
* `strongSetLE_maximizers_iff`: Milgrom and Shannon (1994), Theorem 4.
* `strongSetLE_ofValue`, `strongSetLE_ofValue_iff`: the same results for value-induced choice.
  The characterization takes values in a total preorder, such as `ℝ`.
* `singleCrossing_iff_lt`: for partially ordered actions and parameters, the paper's strict
  binders give the same condition.
* `Quasisupermodular.isSublattice_maximizers`: maximizers on a sublattice form a sublattice.
* `exists_monotone_maximizer_eq_iff`: a compatible monotone optimal policy can attain exactly
  the maximizers satisfying the observation bounds at a given parameter.
* `unique_monotone_maximizer_iff`: the observations identify the policy exactly when these
  bounds leave only the given policy's choice at every parameter.
* `monotone_of_maximizers_eq_singleton`: unique maximizers on rising feasible sets rise with the
  parameter.
* `exists_least_monotone_maximizer_extension`, `exists_greatest_monotone_maximizer_extension`:
  pointwise extremal monotone optimal extensions of monotone optimal observations, under complete
  quasisupermodular preferences with single crossing and nonempty finite menus rising in the
  strong set order.

## Implementation notes

Maximizers are `Choice.maximizers`: the feasible alternatives weakly preferred to every feasible
alternative. Ties are retained and existence is not assumed. Under an incomplete preference, a
maximal alternative, one to which no feasible alternative is strictly preferred, need not be a
maximizer, and even a nonempty finite feasible set can have no maximizer. A set of maximizers may
be empty, and the empty set lies both below and above every set in the strong set order. The
strong-set-order comparison assumes no finiteness, completeness of the lattice, or topology.

The paper states its conditions for real-valued objectives. Here they are stated for preferences,
and the strict clauses use strict preference `≺[R]`. `quasisupermodular_ofUtility_iff` and
`singleCrossing_ofUtility_iff` recover the paper's `≤` and `<` clauses for value functions. The
`strict` clause of `SingleCrossing` is part of the paper's single crossing property. It is weaker
than the paper's separate *strict* single crossing property, which is not formalized here.

Sufficiency does not need complete preferences, but it compares maximizers in this sense, not
maximal alternatives. When either feasible set has no maximizer, its conclusion holds trivially.
Necessity uses completeness, and it uses only two-point chains as feasible sets: `{x ⊓ y, x}` and
`{y, x ⊔ y}` for quasisupermodularity, and `{x, y}` with `x ≤ y` for single crossing. The
necessity lemmas therefore assume monotonicity on sublattices only. Without completeness,
necessity fails: the test file `MathEconLibTest/ComparativeStatics/Counterexamples.lean` gives an
incomplete preference whose maximizers rise although it is not quasisupermodular.

`SingleCrossing` uses the weak binders `x ≤ y` and `t ≤ t'`, so actions and parameters need only
preorders.

## References

Paul Milgrom and Chris Shannon (1994), *Monotone Comparative Statics*, *Econometrica* **62**(1),
157–180, Theorem 4. [DOI: 10.2307/2951479](https://doi.org/10.2307/2951479).

The Milgrom–Shannon characterization and its original corollaries were ported from the linked
[formalization](https://github.com/Arthur742Ramos/milgrom-shannon-monotonicity-lean/tree/50a69ed78003a84ea849ed72dd24e0146829c4a6)
by its original authors. The extremal extensions of observed choices follow from the
strong-set-order comparison.

## Tags

monotone comparative statics, quasisupermodularity, single crossing, strong set order, argmax
-/

@[expose] public section

namespace MathEconLib.ComparativeStatics

open Preferences Choice

variable {X T V : Type*}

/-- Quasisupermodularity (Milgrom and Shannon, 1994, p. 162): if `x` is weakly (strictly)
preferred to `x ⊓ y`, then `x ⊔ y` is weakly (strictly) preferred to `y`. -/
@[mk_iff]
structure Quasisupermodular [Lattice X] (R : Preference X) : Prop where
  /-- A weak gain from `x ⊓ y` to `x` gives a weak gain from `y` to `x ⊔ y`. -/
  weak : ∀ x y : X, x ⊓ y ≼[R] x → y ≼[R] x ⊔ y
  /-- A strict gain from `x ⊓ y` to `x` gives a strict gain from `y` to `x ⊔ y`. -/
  strict : ∀ x y : X, x ⊓ y ≺[R] x → y ≺[R] x ⊔ y

/-- The single crossing property in `(x; t)` (Milgrom and Shannon, 1994, p. 160): for actions
`x ≤ y` and parameters `t ≤ t'`, a weak (strict) preference for `y` over `x` at `t` persists at
`t'`. The `strict` clause is part of this property, not the paper's stronger strict single
crossing property. -/
@[mk_iff]
structure SingleCrossing [Preorder X] [Preorder T] (R : T → Preference X) : Prop where
  /-- A weak preference for the larger action persists as the parameter rises. -/
  weak : ∀ ⦃x y : X⦄ ⦃t t' : T⦄, x ≤ y → t ≤ t' → x ≼[R t] y → x ≼[R t'] y
  /-- A strict preference for the larger action persists as the parameter rises. -/
  strict : ∀ ⦃x y : X⦄ ⦃t t' : T⦄, x ≤ y → t ≤ t' → x ≺[R t] y → x ≺[R t'] y

/-- Quasisupermodularity of a value function, in the paper's `≤` and `<` form. -/
theorem quasisupermodular_ofUtility_iff [Lattice X] [Preorder V] {u : X → V} :
    Quasisupermodular (Preference.ofUtility u) ↔
      (∀ x y, u (x ⊓ y) ≤ u x → u y ≤ u (x ⊔ y)) ∧
        ∀ x y, u (x ⊓ y) < u x → u y < u (x ⊔ y) := by
  simp only [quasisupermodular_iff, Preference.ofUtility_le_iff, Preference.ofUtility_lt_iff]

/-- Single crossing of a parameterized value function, in the paper's `≤` and `<` form. -/
theorem singleCrossing_ofUtility_iff [Preorder X] [Preorder T] [Preorder V] {f : X → T → V} :
    (SingleCrossing fun t ↦ Preference.ofUtility (f · t)) ↔
      (∀ ⦃x y : X⦄ ⦃t t' : T⦄, x ≤ y → t ≤ t' → f x t ≤ f y t → f x t' ≤ f y t') ∧
        ∀ ⦃x y : X⦄ ⦃t t' : T⦄, x ≤ y → t ≤ t' → f x t < f y t → f x t' < f y t' := by
  simp only [singleCrossing_iff, Preference.ofUtility_le_iff, Preference.ofUtility_lt_iff]

/-- A constant family of preferences has the single crossing property. -/
theorem singleCrossing_const [Preorder X] [Preorder T] (R : Preference X) :
    SingleCrossing fun _ : T ↦ R :=
  ⟨fun _ _ _ _ _ _ h ↦ h, fun _ _ _ _ _ _ h ↦ h⟩

/-- For partially ordered actions and parameters, single crossing may be stated with the strict
binders `x < y` and `t < t'` of Milgrom and Shannon (1994, p. 160). Equal actions or equal
parameters give only trivial cases. -/
theorem singleCrossing_iff_lt [PartialOrder X] [PartialOrder T] {R : T → Preference X} :
    SingleCrossing R ↔
      (∀ ⦃x y : X⦄ ⦃t t' : T⦄, x < y → t < t' → x ≼[R t] y → x ≼[R t'] y) ∧
        ∀ ⦃x y : X⦄ ⦃t t' : T⦄, x < y → t < t' → x ≺[R t] y → x ≺[R t'] y := by
  refine ⟨fun h ↦ ⟨fun _ _ _ _ hxy ht ↦ h.weak hxy.le ht.le,
    fun _ _ _ _ hxy ht ↦ h.strict hxy.le ht.le⟩, fun ⟨hw, hs⟩ ↦ ⟨?_, ?_⟩⟩
  · intro x y t t' hxy ht h
    rcases lt_or_eq_of_le hxy with hxy | rfl
    · rcases lt_or_eq_of_le ht with ht | rfl
      · exact hw hxy ht h
      · exact h
    · exact (R t').le_refl x
  · intro x y t t' hxy ht h
    rcases lt_or_eq_of_le hxy with hxy | rfl
    · rcases lt_or_eq_of_le ht with ht | rfl
      · exact hs hxy ht h
      · exact h
    · exact ((R t).lt_irrefl x h).elim

/-- Every preference on a linearly ordered set of actions is quasisupermodular. -/
theorem quasisupermodular_of_linearOrder [LinearOrder X] (R : Preference X) :
    Quasisupermodular R := by
  refine ⟨fun x y h ↦ ?_, fun x y h ↦ ?_⟩
  · rcases le_total x y with hxy | hyx
    · rw [sup_eq_right.mpr hxy]
      exact R.le_refl y
    · rw [inf_eq_right.mpr hyx] at h
      rwa [sup_eq_left.mpr hyx]
  · rcases le_total x y with hxy | hyx
    · rw [inf_eq_left.mpr hxy] at h
      exact (R.lt_irrefl x h).elim
    · rw [inf_eq_right.mpr hyx] at h
      rwa [sup_eq_left.mpr hyx]

section Lattice

variable [Lattice X]

/-- The comparison step behind Milgrom and Shannon (1994, Theorem 4). Let `R'` be
quasisupermodular, and suppose that every weak or strict preference of `R` for a larger action
persists under `R'`. Then the maximizers of `R` on `S` lie below the maximizers of `R'` on `S'`
whenever `S` lies below `S'`. The preferences need not be complete. -/
theorem Quasisupermodular.strongSetLE_maximizers {R R' : Preference X}
    (hq : Quasisupermodular R') (hw : ∀ ⦃x y : X⦄, x ≤ y → x ≼[R] y → x ≼[R'] y)
    (hs : ∀ ⦃x y : X⦄, x ≤ y → x ≺[R] y → x ≺[R'] y) {S S' : Set X} (hS : StrongSetLE S S') :
    StrongSetLE (maximizers R S) (maximizers R' S') := by
  intro x hx y hy
  rw [mem_maximizers] at hx hy
  have hinf : x ⊓ y ∈ S := hS.inf_mem hx.1 hy.1
  have hsup : x ⊔ y ∈ S' := hS.sup_mem hx.1 hy.1
  -- Moving up from `x ⊓ y` to `x` is weakly profitable under `R`, and hence under `R'`. So
  -- moving up from `y` to `x ⊔ y` is weakly profitable under `R'`.
  have hup : y ≼[R'] x ⊔ y := hq.weak x y (hw inf_le_left (hx.2 _ hinf))
  -- If moving up to `x` were strictly profitable under `R`, then moving up to `x ⊔ y` would be
  -- strictly profitable under `R'`, and `y` would not be a maximizer.
  have hdown : x ≼[R] x ⊓ y := by
    by_contra hlt
    exact (hq.strict x y (hs inf_le_left ⟨hx.2 _ hinf, hlt⟩)).2 (hy.2 _ hsup)
  exact ⟨(mem_maximizers _).mpr ⟨hinf, fun z hz ↦ R.le_trans (hx.2 z hz) hdown⟩,
    (mem_maximizers _).mpr ⟨hsup, fun z hz ↦ R'.le_trans (hy.2 z hz) hup⟩⟩

/-- Maximizers of a quasisupermodular preference on a sublattice form a sublattice. -/
theorem Quasisupermodular.isSublattice_maximizers {R : Preference X} (hq : Quasisupermodular R)
    {S : Set X} (hS : IsSublattice S) : IsSublattice (maximizers R S) :=
  (hq.strongSetLE_maximizers (fun _ _ _ h ↦ h) (fun _ _ _ h ↦ h)
    hS.strongSetLE_self).isSublattice

/-- **Necessity of quasisupermodularity.** If the maximizers of a complete preference rise in the
strong set order with the feasible set, the preference is quasisupermodular. Only sublattices are
used as feasible sets. -/
theorem quasisupermodular_of_strongSetLE_maximizers {R : CompletePreference X}
    (h : ∀ ⦃S S' : Set X⦄, IsSublattice S → IsSublattice S' → StrongSetLE S S' →
      StrongSetLE (maximizers R S) (maximizers R S')) :
    Quasisupermodular (R : Preference X) := by
  -- If `x` is best on `{x ⊓ y, x}` and `y` is best on `{y, x ⊔ y}`, then so are `x ⊓ y` and
  -- `x ⊔ y`.
  have key {x y : X} (hx : x ⊓ y ≼[R] x) (hy : x ⊔ y ≼[R] y) :
      x ≼[R] x ⊓ y ∧ y ≼[R] x ⊔ y := by
    have hmax := h (IsChain.pair inf_le_left).isSublattice
      (IsChain.pair le_sup_right).isSublattice (strongSetLE_pair_inf_sup x y)
      (a := x) (by simp [hx]) (b := y) (by simp [hy])
    exact ⟨((mem_maximizers _).1 hmax.1).2 x (by simp),
      ((mem_maximizers _).1 hmax.2).2 y (by simp)⟩
  refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
  · exact (R.total y (x ⊔ y)).elim id fun hy ↦ (key hxy hy).2
  · by_contra hn
    exact hxy.2 (key hxy.1 (R.not_lt.mp hn)).1

section Preorder

variable [Preorder T]

/-- **Sufficiency** in Milgrom and Shannon (1994, Theorem 4). If every `R t` is quasisupermodular
and `R` has the single crossing property, then maximizers rise in the strong set order as the
parameter and the feasible set rise. The preferences need not be complete. -/
theorem strongSetLE_maximizers {R : T → Preference X} (hq : ∀ t, Quasisupermodular (R t))
    (hc : SingleCrossing R) {t t' : T} (ht : t ≤ t') {S S' : Set X} (hS : StrongSetLE S S') :
    StrongSetLE (maximizers (R t) S) (maximizers (R t') S') :=
  (hq t').strongSetLE_maximizers (fun _ _ h ↦ hc.weak h ht) (fun _ _ h ↦ hc.strict h ht) hS


/-- Suppose preferences are quasisupermodular and have single crossing, and menus rise in the
strong set order. Given a monotone optimal policy `y` matching the data, a proposed choice at `t`
is attainable exactly when it is optimal and respects all comparable observations. Menus can be
infinite.
Meet with the proposed action below `t`, then join with it above `t`. Both operations apply
at parameters equivalent to `t` in the preorder. -/
theorem exists_monotone_maximizer_eq_iff {R : T → Preference X}
    (hq : ∀ t, Quasisupermodular (R t)) (hc : SingleCrossing R) {S : T → Set X}
    (hS : ∀ ⦃s t : T⦄, s ≤ t → StrongSetLE (S s) (S t))
    {D : Set T} {x y : T → X} (hy : Monotone y) (heq : Set.EqOn y x D)
    (hyM : ∀ s, y s ∈ maximizers (R s) (S s)) (t : T) (a : X) :
    (∃ z : T → X, Monotone z ∧ Set.EqOn z x D ∧
      (∀ s, z s ∈ maximizers (R s) (S s)) ∧ z t = a) ↔
    a ∈ maximizers (R t) (S t) ∧ (∀ s ∈ D, s ≤ t → x s ≤ a) ∧
      (∀ s ∈ D, t ≤ s → a ≤ x s) := by
  classical
  constructor
  · rintro ⟨z, hz, hzD, hzM, rfl⟩
    exact ⟨hzM t, fun _ hs h ↦ (hzD hs).symm.le.trans (hz h),
      fun _ hs h ↦ (hz h).trans (hzD hs).le⟩
  rintro ⟨ha, hlo, hhi⟩
  let w (s : T) := if s ≤ t then y s ⊓ a else y s
  have hw : Monotone w := by
    intro i j hij
    unfold w
    split_ifs with hi hj hj
    · exact inf_le_inf_right _ (hy hij)
    · exact inf_le_left.trans (hy hij)
    · exact (hi (hij.trans hj)).elim
    · exact hy hij
  have hwM (s : T) : w s ∈ maximizers (R s) (S s) := by
    unfold w
    split
    · exact (strongSetLE_maximizers hq hc ‹s ≤ t› (hS ‹s ≤ t›)).inf_mem (hyM s) ha
    · exact hyM s
  refine ⟨fun s ↦ if t ≤ s then a ⊔ w s else w s, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only
    split_ifs with hi hj hj
    · exact sup_le_sup_left (hw hij) _
    · exact (hj (hi.trans hij)).elim
    · exact (hw hij).trans le_sup_right
    · exact hw hij
  · intro s hs
    have hws : w s = x s := by
      unfold w
      rw [heq hs]
      split
      · exact inf_eq_left.mpr (hlo s hs ‹s ≤ t›)
      · rfl
    dsimp only
    rw [hws]
    split
    · exact sup_eq_right.mpr (hhi s hs ‹t ≤ s›)
    · rfl
  · intro s
    dsimp only
    split
    · exact (strongSetLE_maximizers hq hc ‹t ≤ s› (hS ‹t ≤ s›)).sup_mem ha (hwM s)
    · exact hwM s
  · simp only [w, le_refl, ↓reduceIte]
    exact sup_eq_left.mpr inf_le_right

/-- Suppose preferences are quasisupermodular and have single crossing, and menus rise in the
strong set order. Given a compatible monotone optimal policy `y`, observations identify the policy
exactly when the two observation bounds leave no other maximizer at any parameter. No search over
alternative policies is needed. -/
theorem unique_monotone_maximizer_iff {R : T → Preference X}
    (hq : ∀ t, Quasisupermodular (R t)) (hc : SingleCrossing R) {S : T → Set X}
    (hS : ∀ ⦃s t : T⦄, s ≤ t → StrongSetLE (S s) (S t))
    {D : Set T} {x y : T → X} (hy : Monotone y) (heq : Set.EqOn y x D)
    (hyM : ∀ s, y s ∈ maximizers (R s) (S s)) :
    (∃! z : T → X, Monotone z ∧ Set.EqOn z x D ∧ ∀ s, z s ∈ maximizers (R s) (S s)) ↔
    ∀ t, ∀ a ∈ maximizers (R t) (S t), (∀ s ∈ D, s ≤ t → x s ≤ a) →
      (∀ s ∈ D, t ≤ s → a ≤ x s) → a = y t := by
  constructor
  · intro hu t a ha hlo hhi
    obtain ⟨z, hz, hzD, hzM, rfl⟩ :=
      (exists_monotone_maximizer_eq_iff hq hc hS hy heq hyM t a).2 ⟨ha, hlo, hhi⟩
    exact congrFun (hu.unique ⟨hz, hzD, hzM⟩ ⟨hy, heq, hyM⟩) t
  · intro h
    refine ⟨y, ⟨hy, heq, hyM⟩, ?_⟩
    rintro z ⟨hz, hzD, hzM⟩
    exact funext fun t ↦ h t (z t) (hzM t) (fun _ hs hst ↦ (hzD hs).symm.le.trans (hz hst))
      (fun _ hs hts ↦ (hz hts).trans (hzD hs).le)

/-- Under quasisupermodularity and single crossing, maximizers on a fixed feasible sublattice
rise in the strong set order with the parameter. -/
theorem strongSetLE_maximizers_of_isSublattice {R : T → Preference X}
    (hq : ∀ t, Quasisupermodular (R t)) (hc : SingleCrossing R) {S : Set X}
    (hS : IsSublattice S) {t t' : T} (ht : t ≤ t') :
    StrongSetLE (maximizers (R t) S) (maximizers (R t') S) :=
  strongSetLE_maximizers hq hc ht hS.strongSetLE_self

/-- **Necessity of single crossing.** If the maximizers of complete preferences rise in the strong
set order with the parameter on a fixed feasible set, the family has the single crossing property.
Only sublattices are used as feasible sets. -/
theorem singleCrossing_of_strongSetLE_maximizers {R : T → CompletePreference X}
    (h : ∀ ⦃t t' : T⦄, t ≤ t' → ∀ ⦃S : Set X⦄, IsSublattice S →
      StrongSetLE (maximizers (R t) S) (maximizers (R t') S)) :
    SingleCrossing fun t ↦ (R t : Preference X) := by
  -- If `y` is best on `{x, y}` at `t` and `x` is best at `t'`, then `x` is also best at `t`, and
  -- `y` is also best at `t'`.
  have key {x y : X} {t t' : T} (hxy : x ≤ y) (ht : t ≤ t') (hy : x ≼[R t] y)
      (hx : y ≼[R t'] x) : y ≼[R t] x ∧ x ≼[R t'] y := by
    have hmax := h ht (IsChain.pair hxy).isSublattice (a := y) (by simp [hy]) (b := x)
      (by simp [hx])
    rw [inf_eq_right.mpr hxy, sup_eq_left.mpr hxy] at hmax
    exact ⟨((mem_maximizers _).1 hmax.1).2 y (by simp),
      ((mem_maximizers _).1 hmax.2).2 x (by simp)⟩
  refine ⟨fun x y t t' hxy ht hy ↦ ?_, fun x y t t' hxy ht hy ↦ ?_⟩
  · exact ((R t').total x y).elim id fun hx ↦ (key hxy ht hy hx).2
  · by_contra hn
    exact hy.2 (key hxy ht hy.1 ((R t').not_lt.mp hn)).1

/-- **Milgrom and Shannon (1994), Theorem 4.** For complete preferences, maximizers rise in the
strong set order whenever the parameter and the feasible set rise if and only if every `R t` is
quasisupermodular and `R` has the single crossing property. -/
theorem strongSetLE_maximizers_iff {R : T → CompletePreference X} :
    (∀ ⦃t t' : T⦄, t ≤ t' → ∀ ⦃S S' : Set X⦄, StrongSetLE S S' →
        StrongSetLE (maximizers (R t) S) (maximizers (R t') S')) ↔
      (∀ t, Quasisupermodular (R t : Preference X)) ∧
        SingleCrossing fun t ↦ (R t : Preference X) :=
  ⟨fun h ↦ ⟨fun _ ↦ quasisupermodular_of_strongSetLE_maximizers fun _ _ _ _ hS ↦ h le_rfl hS,
      singleCrossing_of_strongSetLE_maximizers fun _ _ ht _ hS ↦ h ht hS.strongSetLE_self⟩,
    fun ⟨hq, hc⟩ _ _ ht _ _ hS ↦ strongSetLE_maximizers hq hc ht hS⟩

/-- Sufficiency for value-induced choice, with values in any preorder. -/
theorem strongSetLE_ofValue [Preorder V] {f : X → T → V}
    (hq : ∀ t, Quasisupermodular (Preference.ofUtility (f · t)))
    (hc : SingleCrossing fun t ↦ Preference.ofUtility (f · t)) {t t' : T} (ht : t ≤ t')
    {S S' : Set X} (hS : StrongSetLE S S') :
    StrongSetLE (ChoiceFunction.ofValue (f · t) S) (ChoiceFunction.ofValue (f · t') S') :=
  strongSetLE_maximizers hq hc ht hS

/-- **Milgrom and Shannon (1994), Theorem 4**, for value functions with values in a total
preorder, such as `ℝ`. `quasisupermodular_ofUtility_iff` and `singleCrossing_ofUtility_iff`
unfold the two conditions to the paper's `≤` and `<` clauses. -/
theorem strongSetLE_ofValue_iff [Preorder V] [Std.Total (α := V) (· ≤ ·)] {f : X → T → V} :
    (∀ ⦃t t' : T⦄, t ≤ t' → ∀ ⦃S S' : Set X⦄, StrongSetLE S S' →
        StrongSetLE (ChoiceFunction.ofValue (f · t) S) (ChoiceFunction.ofValue (f · t') S')) ↔
      (∀ t, Quasisupermodular (Preference.ofUtility (f · t))) ∧
        SingleCrossing fun t ↦ Preference.ofUtility (f · t) :=
  strongSetLE_maximizers_iff (R := fun t ↦ CompletePreference.ofUtility (f · t))

/-- Under quasisupermodularity and single crossing, suppose every feasible set `S t` has the
unique maximizer `x t`, and the feasible sets rise in the strong set order with the parameter.
Then `x` is monotone. For a fixed feasible sublattice `S`, take `fun _ ↦ S`. -/
theorem monotone_of_maximizers_eq_singleton {R : T → Preference X}
    (hq : ∀ t, Quasisupermodular (R t)) (hc : SingleCrossing R) {S : T → Set X}
    (hS : ∀ ⦃t t' : T⦄, t ≤ t' → StrongSetLE (S t) (S t')) {x : T → X}
    (hx : ∀ t, maximizers (R t) (S t) = {x t}) : Monotone x := fun t t' ht ↦ by
  simpa only [hx, strongSetLE_singleton_iff] using strongSetLE_maximizers hq hc ht (hS ht)


private theorem exists_least_selection {M : T → Set X}
    (hm : ∀ ⦃s t⦄, s ≤ t → StrongSetLE (M s) (M t))
    (hfin : ∀ t, (M t).Finite) (hne : ∀ t, (M t).Nonempty)
    {D : Set T} {x : T → X} (hx : MonotoneOn x D) (hobs : ∀ t ∈ D, x t ∈ M t) :
    ∃ y : T → X, IsLeast {z | Monotone z ∧ Set.EqOn z x D ∧ ∀ t, z t ∈ M t} y := by
  let A (t : T) := {a ∈ M t | ∀ s ∈ D, s ≤ t → x s ≤ a}
  have hex (t : T) : ∃ a, Minimal (· ∈ A t) a := by
    have hf := hfin t
    obtain ⟨a, ha, hmax⟩ := hf.exists_maximal (hne t)
    refine (hf.subset (show A t ⊆ M t from fun _ h ↦ h.1)).exists_minimal ⟨a, ha, ?_⟩
    intro s hs hst
    exact le_sup_left.trans (hmax ((hm hst).sup_mem (hobs s hs) ha) le_sup_right)
  choose y hy using hex
  have lower {s t : T} (hst : s ≤ t) {a : X} (ha : a ∈ A t) : y s ≤ a := by
    have hmem : y s ⊓ a ∈ A s :=
      ⟨(hm hst).inf_mem (hy s).1.1 ha.1, fun r hr hrs ↦
        le_inf ((hy s).1.2 r hr hrs) (ha.2 r hr (hrs.trans hst))⟩
    exact ((hy s).2 hmem inf_le_left).trans inf_le_right
  refine ⟨y, ⟨fun s t h ↦ lower h (hy t).1, ?_, fun t ↦ (hy t).1.1⟩, ?_⟩
  · intro t ht
    exact le_antisymm (lower le_rfl ⟨hobs t ht, fun _ hs h ↦ hx hs ht h⟩)
      ((hy t).1.2 t ht le_rfl)
  · rintro z ⟨hz, heq, hzmem⟩ t
    exact lower le_rfl ⟨hzmem t, fun s hs h ↦ (heq hs).symm.le.trans (hz h)⟩

/-- Assume complete quasisupermodular preferences with single crossing and nonempty finite
menus that rise in the strong set order. A monotone choice of maximizers on any observed set
of parameters extends to a monotone choice everywhere, even with ties. The extension can be
taken pointwise least among all such extensions. Neither the parameter preorder nor the
observed set needs to be finite.

At each parameter retain the maximizers above all observations at weakly lower parameters.
A maximal maximizer survives by join closure. Taking a minimal survivor then gives the least
one by meet closure, and the same meet argument compares survivors across parameters. -/
theorem exists_least_monotone_maximizer_extension {R : T → CompletePreference X}
    (hq : ∀ t, Quasisupermodular (R t : Preference X))
    (hc : SingleCrossing fun t ↦ (R t : Preference X)) {S : T → Set X}
    (hS : ∀ ⦃t t' : T⦄, t ≤ t' → StrongSetLE (S t) (S t'))
    (hfin : ∀ t, (S t).Finite) (hne : ∀ t, (S t).Nonempty)
    {D : Set T} {x : T → X} (hx : MonotoneOn x D)
    (hobs : ∀ t ∈ D, x t ∈ maximizers (R t) (S t)) :
    ∃ y : T → X, IsLeast {z | Monotone z ∧ Set.EqOn z x D ∧
      ∀ t, z t ∈ maximizers (R t) (S t)} y := by
  exact exists_least_selection (M := fun t ↦ maximizers (R t) (S t))
    (fun _ _ h ↦ strongSetLE_maximizers hq hc h (hS h))
    (fun t ↦ (hfin t).subset (maximizers_subset _ _))
    (fun t ↦ maximizers_nonempty_of_finite (R t) (hfin t) (hne t)) hx hobs

/-- Assume complete quasisupermodular preferences with single crossing and nonempty finite
menus that rise in the strong set order. A monotone choice of maximizers on any observed set
of parameters extends to a pointwise greatest monotone optimal policy agreeing with those
observations. Neither the parameter preorder nor the observed set needs to be finite.
Reverse both orders on the maximizer correspondence, keeping preferences unchanged. -/
theorem exists_greatest_monotone_maximizer_extension {R : T → CompletePreference X}
    (hq : ∀ t, Quasisupermodular (R t : Preference X))
    (hc : SingleCrossing fun t ↦ (R t : Preference X)) {S : T → Set X}
    (hS : ∀ ⦃t t' : T⦄, t ≤ t' → StrongSetLE (S t) (S t'))
    (hfin : ∀ t, (S t).Finite) (hne : ∀ t, (S t).Nonempty)
    {D : Set T} {x : T → X} (hx : MonotoneOn x D)
    (hobs : ∀ t ∈ D, x t ∈ maximizers (R t) (S t)) :
    ∃ y : T → X, IsGreatest {z | Monotone z ∧ Set.EqOn z x D ∧
      ∀ t, z t ∈ maximizers (R t) (S t)} y := by
  let M (t : T) := maximizers (R t) (S t)
  have hm : ∀ ⦃s t⦄, s ≤ t → StrongSetLE (M s) (M t) :=
    fun _ _ h ↦ strongSetLE_maximizers hq hc h (hS h)
  have hd : ∀ ⦃s t : Tᵒᵈ⦄, s ≤ t → StrongSetLE (X := Xᵒᵈ) (M s) (M t) := by
    intro s t h a ha b hb
    rw [sup_comm, inf_comm]
    exact ⟨(hm h).sup_mem hb ha, (hm h).inf_mem hb ha⟩
  obtain ⟨y, ⟨hy, heq, hmem⟩, hmax⟩ := exists_least_selection (T := Tᵒᵈ) (X := Xᵒᵈ)
    (M := M) hd (fun t ↦ (hfin t).subset (maximizers_subset _ _))
    (fun t ↦ maximizers_nonempty_of_finite (R t) (hfin t) (hne t))
    (D := D) (x := x) (fun _ hs _ ht h ↦ hx ht hs h) hobs
  refine ⟨y, ⟨fun _ _ h ↦ hy h, heq, hmem⟩, ?_⟩
  rintro z ⟨hz, hzD, hzmem⟩
  exact hmax (a := z) ⟨fun _ _ h ↦ hz h, hzD, hzmem⟩

end Preorder

end Lattice

end MathEconLib.ComparativeStatics
