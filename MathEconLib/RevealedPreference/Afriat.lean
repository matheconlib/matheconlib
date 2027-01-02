/-
Copyright (c) 2026 Victor H. Aguiar, Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar, Yuanhongde Wang
-/
module

public import MathEconLib.RevealedPreference.GARP

/-!
# The complete finite Afriat theorem

For a nonempty finite dataset, GARP is equivalent to positive-multiplier Afriat
inequalities and to a continuous, concave, strictly increasing utility rationalization.
The explicit utility is the minimum of finitely many affine support planes, defined
on the entire bundle space; rationalization is required on observed nonnegative budgets.

Continuity and concavity hold globally. Strict increase uses weak coordinate dominance
with unequal bundles. Observed choices are weak maximizers: neither unique demand nor
nonempty choice on every unobserved menu is asserted. The lower-envelope construction
requires a nonempty observation type; the graph/certificate theorem also allows empty data.

## References and provenance

Sidney N. Afriat (1967), *The Construction of Utility Functions from Expenditure Data*,
International Economic Review **8**(1), 67–77.
[DOI: 10.2307/2525382](https://doi.org/10.2307/2525382).

Hal R. Varian (1982), *The Nonparametric Approach to Demand Analysis*,
Econometrica **50**(4), 945–973.
[DOI: 10.2307/1912771](https://doi.org/10.2307/1912771).

Ported from Victor H. Aguiar's Apache-2.0 Lean development
[WGARP Lean](https://github.com/vaguiarl/wgarp-lean), module `GlobalAfriat`.
The finite classical Afriat result is covered; the pairwise WGARP and infinite-data
extensions are outside this module's scope.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace MathEconLib.RevealedPreference

variable {L : ℕ} {T : Type*}

theorem directlyRevealedPreferred_mono_of_utilityRationalization
    (D : Dataset L T) (u : Utility L) (hrat : UtilityRationalizes D u)
    {s t : T} (hst : DirectlyRevealedPreferred D.price D.choice s t) :
    u (D.choice t) ≤ u (D.choice s) := by
  apply hrat s (D.choice t)
  exact ⟨D.choice_nonneg t, hst⟩

theorem revealedPreferred_mono_of_utilityRationalization
    (D : Dataset L T) (u : Utility L) (hrat : UtilityRationalizes D u)
    {s t : T} (hst : RevealedPreferred D.price D.choice s t) :
    u (D.choice t) ≤ u (D.choice s) := by
  exact revealedPreferred_mono D.price D.choice (fun t => u (D.choice t))
    (fun {_ _} h => directlyRevealedPreferred_mono_of_utilityRationalization D u hrat h) hst

/-- A strictly increasing ordinary utility rationalization satisfies GARP.
The proof makes local nonsatiation explicit using the interior-budget
perturbation lemma. -/
theorem garp_of_strictlyIncreasing_utilityRationalization
    (D : Dataset L T) (u : Utility L)
    (hinc : StrictlyIncreasing u) (hrat : UtilityRationalizes D u) :
    GARP D := by
  intro s t hst hcheap
  have hchain : u (D.choice t) ≤ u (D.choice s) :=
    revealedPreferred_mono_of_utilityRationalization D u hrat hst
  have hgap : 0 < expenditureGap D t s :=
    (strictlyCheaperAt_iff_expenditureGap_pos D t s).1 hcheap
  obtain ⟨z, hzdom, hzbudget⟩ :=
    exists_strictDominating_affordable D t s hgap
  have hstrict : u (D.choice s) < u z := hinc hzdom
  have hbudget : u z ≤ u (D.choice t) := hrat t z hzbudget
  exact (not_lt_of_ge hchain) (hstrict.trans_le hbudget)

/-- Existence of a continuous, concave, strictly increasing ordinary utility
that rationalizes the finite dataset. -/
def HasRegularUtilityRationalization (D : Dataset L T) : Prop :=
  ∃ u : Utility L,
    Continuous u ∧
    ConcaveOn ℝ Set.univ u ∧
    StrictlyIncreasing u ∧
    UtilityRationalizes D u

/-- Constructive finite Afriat theorem: GARP yields a regular rationalizing
utility, selected as an explicit finite lower envelope. -/
theorem hasRegularUtilityRationalization_of_garp
    [Finite T] [Nonempty T] (D : Dataset L T) (hG : GARP D) :
    HasRegularUtilityRationalization D := by
  let := Fintype.ofFinite T
  obtain ⟨U, lam, hpos, hA⟩ :=
    graphGARP_implies_afriatInequalities D.price D.choice hG
  exact ⟨globalAfriatUtility U lam D.price D.choice,
    globalAfriatUtility_continuous U lam D.price D.choice,
    globalAfriatUtility_concaveOn U lam D.price D.choice,
    globalAfriatUtility_strictlyIncreasing U lam D.price D.choice D.price_pos hpos,
    globalAfriatUtility_rationalizes D U lam hA hpos⟩

/-- Full finite Afriat theorem in the dataset's economic language. -/
theorem garp_iff_hasRegularUtilityRationalization
    [Finite T] [Nonempty T] (D : Dataset L T) :
    GARP D ↔ HasRegularUtilityRationalization D := by
  constructor
  · exact hasRegularUtilityRationalization_of_garp D
  · rintro ⟨u, _hcontinuous, _hconcave, hinc, hrat⟩
    exact garp_of_strictlyIncreasing_utilityRationalization D u hinc hrat

/-- A single theorem exposing both finite Afriat certificates and the regular
rationalizing utility they generate. -/
theorem garp_iff_exists_afriatCertificate_and_regularUtility
    [Fintype T] [Nonempty T] (D : Dataset L T) :
    GARP D ↔
      (∃ U lam,
        PositiveMultipliers lam ∧
        AfriatInequalities U lam D.price D.choice ∧
        Continuous (globalAfriatUtility U lam D.price D.choice) ∧
        ConcaveOn ℝ Set.univ (globalAfriatUtility U lam D.price D.choice) ∧
        StrictlyIncreasing (globalAfriatUtility U lam D.price D.choice) ∧
        UtilityRationalizes D (globalAfriatUtility U lam D.price D.choice)) := by
  constructor
  · intro hG
    obtain ⟨U, lam, hpos, hA⟩ :=
      graphGARP_implies_afriatInequalities D.price D.choice hG
    exact ⟨U, lam, hpos, hA,
      globalAfriatUtility_continuous U lam D.price D.choice,
      globalAfriatUtility_concaveOn U lam D.price D.choice,
      globalAfriatUtility_strictlyIncreasing U lam D.price D.choice D.price_pos hpos,
      globalAfriatUtility_rationalizes D U lam hA hpos⟩
  · rintro ⟨_U, _lam, _hpos, _hA, _hcontinuous, _hconcave, hinc, hrat⟩
    exact garp_of_strictlyIncreasing_utilityRationalization D _ hinc hrat

private theorem exists_afriatInequalities_with_ranking [Finite T] {α : Type*} [LinearOrder α]
    (p q : T → Bundle L) (r : T → α)
    (hweak : ∀ s t, DirectlyRevealedPreferred p q s t → r t ≤ r s)
    (hstrict : ∀ s t, StrictlyCheaperAt p q s t → r t < r s) :
    ∃ U lam, PositiveMultipliers lam ∧ AfriatInequalities U lam p q ∧
      ∀ s t, U s ≤ U t ↔ r s ≤ r t := by
  classical
  let := Fintype.ofFinite T
  -- Tighten each support bound so that its sign records the proposed comparison.
  have bounds (s t : T) : ∃ d : ℝ, d ≤ dot (p s) (q t) - dot (p s) (q s) ∧
      (d ≤ 0 ↔ r t ≤ r s) ∧ (d < 0 ↔ r t < r s) := by
    rcases lt_trichotomy (r t) (r s) with h | h | h
    · let d := min (dot (p s) (q t) - dot (p s) (q s)) (-1)
      have hd : d < 0 := lt_of_le_of_lt (min_le_right _ _) neg_one_lt_zero
      exact ⟨d, min_le_left _ _, iff_of_true hd.le h.le, iff_of_true hd h⟩
    · have hle : dot (p s) (q s) ≤ dot (p s) (q t) :=
        le_of_not_gt fun hc => (hstrict s t hc).ne h
      exact ⟨0, sub_nonneg.mpr hle, by simp [h], by simp [h]⟩
    · have hlt : dot (p s) (q s) < dot (p s) (q t) :=
        lt_of_not_ge fun hd => h.not_ge (hweak s t hd)
      exact ⟨_, le_rfl, iff_of_false (sub_pos.mpr hlt).not_ge h.not_ge,
        iff_of_false (sub_pos.mpr hlt).not_gt h.not_gt⟩
  choose d hbound hle hlt using bounds
  -- The graph theorem permits signed prices. Unit purchases realize the tightened
  -- matrix as expenditures, with zero on the diagonal.
  let e := Fintype.equivFin T
  let P : T → Bundle (Fintype.card T) := fun s i => d s (e.symm i)
  let Q : T → Bundle (Fintype.card T) := fun t => Pi.single (e t) 1
  have cost (s t : T) : dot (P s) (Q t) = d s t := by
    simp [dot, Q, P]
  have own (s : T) : dot (P s) (Q s) = 0 := by
    rw [cost]
    exact le_antisymm ((hle s s).mpr le_rfl)
      (le_of_not_gt fun h => lt_irrefl _ ((hlt s s).mp h))
  have direct (s t : T) : DirectlyRevealedPreferred P Q s t ↔ r t ≤ r s := by
    rw [DirectlyRevealedPreferred, own, cost, hle]
  have hG : GraphGARP P Q := by
    intro s t hst
    have hr : r t ≤ r s := by
      induction hst with
      | refl => exact le_rfl
      | tail _ h ih => exact ((direct _ _).mp h).trans ih
    intro hc
    rw [StrictlyCheaperAt, own, cost, hlt] at hc
    exact hc.not_ge hr
  obtain ⟨U, lam, hpos, hA⟩ := graphGARP_implies_afriatInequalities P Q hG
  have bound (s t : T) : U t ≤ U s + lam s * d s t := by
    simpa only [globalAfriatSupport, own, cost, sub_zero] using hA t s
  refine ⟨U, lam, hpos, ?_, ?_⟩
  · intro t s
    exact (bound s t).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (hbound s t) (hpos s).le) _)
  · intro s t
    refine ⟨fun h => le_of_not_gt fun hlt' => ?_, fun h =>
      directlyRevealedPreferred_mono_of_afriat U lam P Q hA hpos ((direct t s).mpr h)⟩
    have hneg := mul_neg_of_pos_of_neg (hpos s) ((hlt s t).mpr hlt')
    exact (not_lt_of_ge h) ((bound s t).trans_lt (add_lt_of_neg_right _ hneg))

/-- A finite dataset admits a continuous, concave, strictly increasing rationalizer with
observed ranking `r` iff each purchase ranks at least as high as every observed bundle
affordable on its budget, and strictly higher than every strictly cheaper one.
This preserves all ties, not numerical spacings. Neither GARP nor a nonempty sample
is required as a hypothesis. -/
theorem exists_regular_utilityRationalization_with_ranking_iff [Finite T]
    {α : Type*} [LinearOrder α] (D : Dataset L T) (r : T → α) :
    (∃ u : Utility L, Continuous u ∧ ConcaveOn ℝ Set.univ u ∧ StrictlyIncreasing u ∧
      UtilityRationalizes D u ∧ ∀ s t, u (D.choice s) ≤ u (D.choice t) ↔ r s ≤ r t) ↔
    (∀ s t, DirectlyRevealedPreferred D.price D.choice s t → r t ≤ r s) ∧
    (∀ s t, StrictlyCheaperAt D.price D.choice s t → r t < r s) := by
  constructor
  · rintro ⟨u, _, _, hi, hu, hr⟩
    constructor
    · intro s t h
      exact (hr t s).mp (directlyRevealedPreferred_mono_of_utilityRationalization D u hu h)
    · intro s t h
      obtain ⟨z, hz, ha⟩ := exists_strictDominating_affordable D s t
        ((strictlyCheaperAt_iff_expenditureGap_pos D s t).mp h)
      exact lt_of_not_ge fun hle => ((hi hz).trans_le (hu s z ha)).not_ge ((hr s t).mpr hle)
  · rintro ⟨hweak, hstrict⟩
    rcases isEmpty_or_nonempty T with hT | hT
    · refine ⟨dot (fun _ => 1), continuous_dot _, ⟨convex_univ, ?_⟩, ?_,
        fun t => isEmptyElim t, fun t => isEmptyElim t⟩
      · intro x _ y _ a b _ _ _
        exact (dot_add_smul _ _ _ _ _).ge
      · intro x y h
        exact dot_strictlyIncreasing_of_pos (fun _ => zero_lt_one) h
    let := Fintype.ofFinite T
    obtain ⟨U, lam, hpos, hA, hr⟩ :=
      exists_afriatInequalities_with_ranking D.price D.choice r hweak hstrict
    refine ⟨globalAfriatUtility U lam D.price D.choice,
      globalAfriatUtility_continuous _ _ _ _, globalAfriatUtility_concaveOn _ _ _ _,
      globalAfriatUtility_strictlyIncreasing _ _ _ _ D.price_pos hpos,
      globalAfriatUtility_rationalizes D U lam hA hpos, ?_⟩
    intro s t
    rw [globalAfriatUtility_eq_observed _ _ _ _ hA,
      globalAfriatUtility_eq_observed _ _ _ _ hA, hr]

end MathEconLib.RevealedPreference
