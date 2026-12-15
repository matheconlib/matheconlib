/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Galor–Moav (2002): hereditary composition and endogenous growth

Equations (8), (13)–(22), (25) and Appendix 1 assumption A5 of Galor and
Moav, QJE 117(4), 1133–1191. Type a values quality more than type b.
The schooling policies are inputs. Their optimality is addressed separately
in the household application. Labor supply includes time spent rearing children (14)–(15).
The next wage is a market-clearing selector, not an exogenous wage law.
`Clears` records the equilibrium equation that the selector must satisfy.

The growth bound uses a sufficient condition from A5. The phase portrait
and historical calibration are outside its scope.

## References

Oded Galor and Omer Moav (2002), *Natural Selection and the Origin of Economic
Growth*, *Quarterly Journal of Economics* **117**(4), 1133–1191.
[Paper](https://warwick.ac.uk/fac/soc/economics/staff/omoav/qjec_117_04_1133_0.pdf).
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedMoav

def childTime (γ c z : ℝ) : ℝ := min γ (1 - c / z)
def fertility (γ c δ z e : ℝ) : ℝ := childTime γ c z / (δ + e)
def laborShare (γ c z : ℝ) : ℝ := 1 - childTime γ c z

def mean (q a b : ℝ) : ℝ := q * a + (1 - q) * b
def nextShare (q a b : ℝ) : ℝ := q * a / mean q a b

theorem mean_pos {q a b : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (ha : 0 < a) (hb : 0 < b) : 0 < mean q a b := by
  unfold mean
  have := mul_nonneg hq ha.le
  have := mul_nonneg (sub_nonneg.mpr hq1) hb.le
  rcases lt_or_eq_of_le hq with h | h
  · have := mul_pos h ha
    linarith
  · subst q
    simpa using hb

theorem nextShare_mem {q a b : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (ha : 0 < a) (hb : 0 < b) :
    0 ≤ nextShare q a b ∧ nextShare q a b ≤ 1 := by
  have hm := mean_pos hq hq1 ha hb
  unfold nextShare
  constructor
  · exact div_nonneg (mul_nonneg hq ha.le) hm.le
  · apply (div_le_one hm).mpr
    unfold mean
    have := mul_nonneg (sub_nonneg.mpr hq1) hb.le
    linarith

theorem selection_identity {q a b : ℝ} (hm : mean q a b ≠ 0) :
    nextShare q a b - q = q * (1 - q) * (a - b) / mean q a b := by
  unfold nextShare
  field_simp
  unfold mean
  ring

theorem selection_increases_iff {q a b : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hm : 0 < mean q a b) : q < nextShare q a b ↔ b < a := by
  rw [← sub_pos, selection_identity hm.ne', div_pos_iff]
  have hp : 0 < q * (1 - q) := mul_pos hq (sub_pos.mpr hq1)
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · have := (mul_pos_iff_of_pos_left hp).mp h
      linarith
    · linarith
  · intro h
    exact Or.inl ⟨mul_pos hp (sub_pos.mpr h), hm⟩

theorem selection_decreases_iff {q a b : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hm : 0 < mean q a b) : nextShare q a b < q ↔ a < b := by
  rw [← sub_neg, selection_identity hm.ne', div_neg_iff]
  have hp : 0 < q * (1 - q) := mul_pos hq (sub_pos.mpr hq1)
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · linarith
    · nlinarith
  · intro h
    exact Or.inr ⟨mul_neg_of_pos_of_neg hp (sub_neg.mpr h), hm⟩

theorem fertility_pos {γ c δ z e : ℝ} (hγ : 0 < γ)
    (hc : 0 ≤ c) (hz : c < z) (he : 0 < δ + e) :
    0 < fertility γ c δ z e := by
  apply div_pos _ he
  apply lt_min hγ
  have hz0 : 0 < z := lt_of_le_of_lt hc hz
  have : c / z < 1 := (div_lt_one hz0).mpr hz
  linarith

/-- Once both subsistence constraints are slack, greater schooling lowers births. -/
theorem wealthy_fertility_reversal {γ c δ za zb ea eb : ℝ}
    (hγ : 0 < γ) (ha : γ ≤ 1 - c / za) (hb : γ ≤ 1 - c / zb)
    (hk : 0 < δ + eb) (he : eb < ea) :
    fertility γ c δ za ea < fertility γ c δ zb eb := by
  simp only [fertility, childTime, min_eq_left ha, min_eq_left hb]
  exact div_lt_div_of_pos_left hγ hk (by linarith)

/-- The exact low-income sufficient condition; it does not assume selection. -/
theorem constrained_fertility_advantage {γ c δ za zb ea eb : ℝ}
    (ha : 1 - c / za ≤ γ) (hb : 1 - c / zb ≤ γ)
    (hka : 0 < δ + ea) (hkb : 0 < δ + eb)
    (hgap : (1 - c / zb) * (δ + ea) < (1 - c / za) * (δ + eb)) :
    fertility γ c δ zb eb < fertility γ c δ za ea := by
  simp only [fertility, childTime, min_eq_right ha, min_eq_right hb]
  exact (div_lt_div_iff₀ hkb hka).mpr hgap

/-- The consumption frontier in potential-income coordinates. -/
theorem consumption_frontier {γ c z : ℝ} (hz : 0 < z) (hγ : γ < 1) :
    γ ≤ 1 - c / z ↔ c / (1 - γ) ≤ z := by
  rw [div_le_iff₀ (sub_pos.mpr hγ)]
  constructor
  · intro h
    have hc : c / z ≤ 1 - γ := by linarith
    have := (div_le_iff₀ hz).mp hc
    nlinarith
  · intro h
    have hc : c / z ≤ 1 - γ := (div_le_iff₀ hz).mpr (by nlinarith)
    linarith

structure Model where
  γ : ℝ
  c : ℝ
  δ : ℝ
  α : ℝ
  X : ℝ
  eA : ℝ → ℝ
  eB : ℝ → ℝ
  h : ℝ → ℝ → ℝ
  φ : ℝ → ℝ

structure State where
  A : ℝ
  L : ℝ
  q : ℝ
  g : ℝ
  w : ℝ

namespace Model

def education (P : Model) (g q : ℝ) : ℝ := mean q (P.eA g) (P.eB g)
def growth (P : Model) (g q : ℝ) : ℝ := P.φ (P.education g q)
def humanA (P : Model) (g : ℝ) : ℝ := P.h (P.eA g) g
def humanB (P : Model) (g : ℝ) : ℝ := P.h (P.eB g) g
def incomeA (P : Model) (s : State) : ℝ := s.w * P.humanA s.g
def incomeB (P : Model) (s : State) : ℝ := s.w * P.humanB s.g

def birthsA (P : Model) (s : State) : ℝ :=
  fertility P.γ P.c P.δ (P.incomeA s) (P.eA (P.growth s.g s.q))
def birthsB (P : Model) (s : State) : ℝ :=
  fertility P.γ P.c P.δ (P.incomeB s) (P.eB (P.growth s.g s.q))
def births (P : Model) (s : State) : ℝ := mean s.q (P.birthsA s) (P.birthsB s)

def effectiveLabor (P : Model) (s : State) : ℝ :=
  s.L * mean s.q (laborShare P.γ P.c (P.incomeA s) * P.humanA s.g)
    (laborShare P.γ P.c (P.incomeB s) * P.humanB s.g)
def resources (P : Model) (s : State) : ℝ := s.A * P.X / P.effectiveLabor s
/-- Wage equals output per efficiency unit; land has no property rights. -/
def Clears (P : Model) (s : State) : Prop := s.w = (P.resources s) ^ P.α

def step (P : Model) (s : State) (nextWage : ℝ) : State where
  A := (1 + P.growth s.g s.q) * s.A
  L := s.L * P.births s
  q := nextShare s.q (P.birthsA s) (P.birthsB s)
  g := P.growth s.g s.q
  w := nextWage

def IsPath (P : Model) (s : ℕ → State) : Prop :=
  (∀ t, s (t + 1) = P.step (s t) (s (t + 1)).w) ∧ ∀ t, P.Clears (s t)

/-- The untruncated fertility formula is used only above subsistence. -/
def Viable (P : Model) (s : State) : Prop :=
  0 < P.γ ∧ 0 ≤ P.c ∧ P.c < P.incomeA s ∧ P.c < P.incomeB s ∧
    0 < P.δ + P.eA (P.growth s.g s.q) ∧
    0 < P.δ + P.eB (P.growth s.g s.q)

theorem viable_births_pos (P : Model) {s : State} (hv : P.Viable s) :
    0 < P.birthsA s ∧ 0 < P.birthsB s := by
  obtain ⟨hγ, hc, hza, hzb, hka, hkb⟩ := hv
  exact ⟨fertility_pos hγ hc hza hka, fertility_pos hγ hc hzb hkb⟩

theorem path_shares (P : Model) {s : ℕ → State} (hs : P.IsPath s)
    (hv : ∀ t, P.Viable (s t)) (h0 : 0 ≤ (s 0).q ∧ (s 0).q ≤ 1) :
    ∀ t, 0 ≤ (s t).q ∧ (s t).q ≤ 1 := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    rw [hs.1 t]
    obtain ⟨ha, hb⟩ := P.viable_births_pos (hv t)
    exact nextShare_mem ih.1 ih.2 ha hb

/-- Effective resource growth uses effective labor, not just headcount. -/
theorem resources_step (P : Model) (s : State) (w : ℝ)
    (hH : P.effectiveLabor s ≠ 0) :
    P.resources (P.step s w) =
      (1 + P.growth s.g s.q) * P.resources s *
        (P.effectiveLabor s / P.effectiveLabor (P.step s w)) := by
  simp only [resources, step]
  field_simp

theorem path_selection_increases_iff (P : Model) {s : ℕ → State}
    (hs : P.IsPath s) (t : ℕ) (hq : 0 < (s t).q) (hq1 : (s t).q < 1)
    (hm : 0 < P.births (s t)) :
    (s t).q < (s (t + 1)).q ↔ P.birthsB (s t) < P.birthsA (s t) := by
  rw [hs.1 t]
  exact selection_increases_iff hq hq1 hm

theorem path_wealthy_selection_reversal (P : Model) {s : ℕ → State}
    (hs : P.IsPath s) (t : ℕ) (hq : 0 < (s t).q) (hq1 : (s t).q < 1)
    (hm : 0 < P.births (s t)) (hγ : 0 < P.γ)
    (ha : P.γ ≤ 1 - P.c / P.incomeA (s t))
    (hb : P.γ ≤ 1 - P.c / P.incomeB (s t))
    (hk : 0 < P.δ + P.eB (P.growth (s t).g (s t).q))
    (he : P.eB (P.growth (s t).g (s t).q) < P.eA (P.growth (s t).g (s t).q)) :
    (s (t + 1)).q < (s t).q := by
  rw [hs.1 t]
  apply (selection_decreases_iff hq hq1 hm).mpr
  exact wealthy_fertility_reversal hγ ha hb hk he

/-- Monotonic schooling and innovation plus the A5 witness give a barrier,
including at q=0 after the quality type's evolutionary advantage reverses. -/
theorem growth_barrier (P : Model) {gstar g q : ℝ}
    (hφ : Monotone P.φ) (hb : Monotone P.eB)
    (hab : P.eB g ≤ P.eA g) (hq : 0 ≤ q)
    (hg : gstar ≤ g) (hA5 : gstar ≤ P.φ (P.eB gstar)) :
    gstar ≤ P.growth g q := by
  apply hA5.trans
  apply hφ
  apply (hb hg).trans
  unfold education mean
  have := mul_nonneg hq (sub_nonneg.mpr hab)
  nlinarith

theorem path_persistent_growth (P : Model) {s : ℕ → State}
    (hs : P.IsPath s) {gstar : ℝ} (hφ : Monotone P.φ) (hb : Monotone P.eB)
    (hab : ∀ g, P.eB g ≤ P.eA g) (hq : ∀ t, 0 ≤ (s t).q)
    (hA5 : gstar ≤ P.φ (P.eB gstar)) (h0 : gstar ≤ (s 0).g) :
    ∀ t, gstar ≤ (s t).g := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    rw [hs.1 t]
    exact P.growth_barrier hφ hb (hab _) (hq t) ih hA5

/-- A one-step composition threshold at any specified current growth rate.
It is not claimed to equal the paper's phase-portrait bifurcation threshold. -/
theorem composition_threshold (P : Model) {g q estar : ℝ}
    (he : P.eB g < P.eA g) (hφ : StrictMono P.φ) :
    P.φ estar ≤ P.growth g q ↔
      (estar - P.eB g) / (P.eA g - P.eB g) ≤ q := by
  rw [growth, hφ.le_iff_le, div_le_iff₀ (sub_pos.mpr he)]
  unfold education mean
  constructor <;> intro h <;> nlinarith

/-- A low region invariant even at the specified upper composition share
prevents takeoff. This is a primitive upper-map restriction, not a trajectory
assumption that growth stays low. -/
theorem growth_below (P : Model) {gbar qbar g q : ℝ}
    (hφ : Monotone P.φ) (ha : Monotone P.eA) (hb : Monotone P.eB)
    (hab : P.eB gbar ≤ P.eA gbar)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hqbar : q ≤ qbar) (hg : g ≤ gbar)
    (hcap : P.growth gbar qbar ≤ gbar) : P.growth g q ≤ gbar := by
  apply le_trans (hφ ?_) hcap
  unfold education mean
  have hA := ha hg
  have hB := hb hg
  have h1 := mul_nonneg hq0 (sub_nonneg.mpr hA)
  have h2 := mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hB)
  have h3 := mul_nonneg (sub_nonneg.mpr hqbar) (sub_nonneg.mpr hab)
  nlinarith

theorem path_failed_takeoff (P : Model) {s : ℕ → State}
    (hs : P.IsPath s) {gbar qbar : ℝ}
    (hφ : Monotone P.φ) (ha : Monotone P.eA) (hb : Monotone P.eB)
    (hab : P.eB gbar ≤ P.eA gbar)
    (hq : ∀ t, 0 ≤ (s t).q ∧ (s t).q ≤ 1 ∧ (s t).q ≤ qbar)
    (hcap : P.growth gbar qbar ≤ gbar) (h0 : (s 0).g ≤ gbar) :
    ∀ t, (s t).g ≤ gbar := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    rw [hs.1 t]
    exact P.growth_below hφ ha hb hab (hq t).1 (hq t).2.1 (hq t).2.2 ih hcap

/-- Without the quality type, zero schooling and zero innovation reproduce
stagnation endogenously at every date. No low-growth path is postulated. -/
theorem pure_quantity_stagnation (P : Model) {s : ℕ → State}
    (hs : P.IsPath s) (he : P.eB 0 = 0) (hφ : P.φ 0 = 0)
    (hq : (s 0).q = 0) (hg : (s 0).g = 0) :
    ∀ t, (s t).q = 0 ∧ (s t).g = 0 := by
  intro t
  induction t with
  | zero => exact ⟨hq, hg⟩
  | succ t ih =>
    rw [hs.1 t]
    constructor
    · simp [step, nextShare, ih.1]
    · simp [step, growth, education, mean, ih.1, ih.2, he, hφ]

/-- Crossing the one-step threshold puts the endogenous path above the
A5 barrier forever, regardless of subsequent changes in composition. -/
theorem takeoff_then_persistent (P : Model) {s : ℕ → State}
    (hs : P.IsPath s) {gstar estar : ℝ} (t₀ : ℕ)
    (hφ : StrictMono P.φ) (hb : Monotone P.eB)
    (hab : ∀ g, P.eB g ≤ P.eA g) (hq : ∀ t, 0 ≤ (s t).q)
    (hA5 : gstar ≤ P.φ (P.eB gstar)) (hstar : gstar = P.φ estar)
    (he : P.eB (s t₀).g < P.eA (s t₀).g)
    (hcross : (estar - P.eB (s t₀).g) /
      (P.eA (s t₀).g - P.eB (s t₀).g) ≤ (s t₀).q) :
    ∀ k, gstar ≤ (s (t₀ + 1 + k)).g := by
  intro k
  induction k with
  | zero =>
    simp only [Nat.add_zero]
    rw [hs.1 t₀]
    change gstar ≤ P.growth (s t₀).g (s t₀).q
    rw [hstar]
    exact (P.composition_threshold he hφ).mpr hcross
  | succ k ih =>
    rw [Nat.add_succ, hs.1 (t₀ + 1 + k)]
    exact P.growth_barrier hφ.monotone hb (hab _) (hq _) ih hA5

end Model
end MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedMoav
