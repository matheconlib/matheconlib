/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.Linarith

/-!
# Paying for information before choosing a control

The free and paid menus can consist of contingent rules on different report
spaces. The agent selects a menu before seeing its report and pays the posted
fee on each paid visit. A rule determines both a return and a transition row.
For a pure information comparison both menus should be induced by the same
primitives with different observation channels. The results also allow changes
in technology. The state must summarize all persistent information.

The marginal price is evaluated at a common continuation. To test never
buying or always buying one only needs the corresponding standalone model.
Ties are included. A permanent subscription is a separate commitment choice.

See Puterman (1994), *Markov Decision Processes*, ch. 6, for the discounted
optimality equations used here.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability MathEconLib.DynamicProgramming.StochasticBellman NNReal

namespace MathEconLib.DynamicProgramming.Acquisition

variable {S A B : Type*} [Fintype S] (F : Model S A) (P : Model S B)
  (fee : S → ℝ) (β : ℝ≥0) (hβ : β < 1)

/-- On each visit either use the free menu or pay for the second menu. -/
def optional : Model S (A ⊕ B) where
  menu s := (F.menu s).disjSum (P.menu s)
  available s := by
    obtain ⟨a, ha⟩ := F.available s
    exact ⟨.inl a, Finset.inl_mem_disjSum.mpr ha⟩
  reward s := Sum.elim (F.reward s) (fun b ↦ P.reward s b - fee s)
  row s := Sum.elim (F.row s) (P.row s)

/-- Gross willingness to pay today, holding subsequent opportunities fixed. -/
def premium (v : S → ℝ) (s : S) : ℝ := bellman P β v s - bellman F β v s

private theorem paid_score (v : S → ℝ) (s : S) (b : B) :
    score (optional F P fee) β v s (.inr b) = score P β v s b - fee s := by
  simp only [score, optional, Sum.elim_inr]
  linarith

/-- Buying is optional again tomorrow, whichever menu is used today. -/
theorem bellman_optional (v : S → ℝ) (s : S) :
    bellman (optional F P fee) β v s = max (bellman F β v s) (bellman P β v s - fee s) := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro x hx
    rcases Finset.mem_disjSum.mp hx with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact (score_le_bellman F β v s ha).trans (le_max_left _ _)
    · rw [paid_score]
      exact (sub_le_sub (score_le_bellman P β v s hb) le_rfl).trans (le_max_right _ _)
  · obtain ⟨a, ha, ea⟩ := attained F β v s
    obtain ⟨b, hb, eb⟩ := attained P β v s
    rw [ea, eb, ← paid_score F P fee β v s b]
    exact max_le
      (score_le_bellman (optional F P fee) β v s (a := .inl a) (Finset.inl_mem_disjSum.mpr ha))
      (score_le_bellman (optional F P fee) β v s (Finset.inr_mem_disjSum.mpr hb))

/-- A paid rule is optimal exactly up to the current premium. This tests a
single visit, holding the continuation fixed as the current quote changes. -/
theorem buy_iff (v : S → ℝ) (s : S) :
    (∃ b ∈ P.menu s, score (optional F P fee) β v s (.inr b) =
      bellman (optional F P fee) β v s) ↔ fee s ≤ premium F P β v s := by
  rw [bellman_optional]
  unfold premium
  constructor
  · rintro ⟨b, hb, h⟩
    rw [paid_score] at h
    have hl := (le_max_left _ _).trans_eq h.symm
    linarith only [hl, score_le_bellman P β v s hb]
  · intro h
    obtain ⟨b, hb, e⟩ := attained P β v s
    exact ⟨b, hb, by rw [paid_score, ← e, max_eq_right (by linarith)]⟩

/-- A free rule remains optimal at a tie. Together with buy_iff this also
characterizes strict preference. -/
theorem skip_iff (v : S → ℝ) (s : S) :
    (∃ a ∈ F.menu s, score (optional F P fee) β v s (.inl a) =
      bellman (optional F P fee) β v s) ↔ premium F P β v s ≤ fee s := by
  rw [bellman_optional]
  unfold premium
  constructor
  · rintro ⟨a, ha, h⟩
    have hl := (le_max_right _ _).trans_eq h.symm
    change bellman P β v s - fee s ≤ score F β v s a at hl
    linarith only [hl, score_le_bellman F β v s ha]
  · intro h
    obtain ⟨a, ha, e⟩ := attained F β v s
    rw [max_eq_left (by linarith)]
    exact ⟨a, ha, e.symm⟩

/-- Optimal contingent purchase at the endogenous continuation. The fee
schedule affects both sides of this comparison. -/
theorem optimal_purchase_iff (s : S) :
    (∃ b ∈ P.menu s, score (optional F P fee) β
      (valueFunction (optional F P fee) β hβ) s (.inr b) =
        valueFunction (optional F P fee) β hβ s) ↔
      fee s ≤ premium F P β (valueFunction (optional F P fee) β hβ) s := by
  simpa only [fixed] using buy_iff F P fee β (valueFunction (optional F P fee) β hβ) s

private theorem eq_value_iff (M : Model S A) (v : S → ℝ) :
    valueFunction M β hβ = v ↔ bellman M β v = v := by
  constructor
  · rintro rfl
    exact fixed _ _ _
  · intro h
    exact ((contracts M β hβ).fixedPoint_unique h).symm

/-- Never buying is optimal from every state iff no single purchase is
profitable when followed by free decisions forever. -/
theorem never_buy_iff :
    valueFunction (optional F P fee) β hβ = valueFunction F β hβ ↔
      ∀ s, premium F P β (valueFunction F β hβ) s ≤ fee s := by
  rw [eq_value_iff, funext_iff]
  apply forall_congr'
  intro s
  rw [bellman_optional, premium, fixed, max_eq_left_iff]
  constructor <;> intro h <;> linarith

/-- Shifting every continuation by the same amount preserves the menu ranking. -/
theorem bellman_sub_const (v : S → ℝ) (d : ℝ) (s : S) :
    bellman F β (fun i ↦ v i - d) s = bellman F β v s - (β : ℝ) * d := by
  have e (a : A) : score F β (fun i ↦ v i - d) s a = score F β v s a - (β : ℝ) * d := by
    unfold score
    rw [FinDist.expect_sub _ v (fun _ ↦ d), FinDist.expect_const, mul_sub, add_sub_assoc]
  apply le_antisymm
  · apply Finset.sup'_le
    intro a ha
    rw [e]
    exact sub_le_sub (score_le_bellman F β v s ha) le_rfl
  · obtain ⟨a, ha, ea⟩ := attained F β v s
    rw [ea, ← e]
    exact score_le_bellman _ _ _ _ ha

variable (c : ℝ)

/-- Commitment to the paid menu with a constant recurring fee. -/
def subscription : Model S B := { P with reward := fun s b ↦ P.reward s b - c }

/-- The discounted cost of a permanent subscription is independent of control. -/
theorem subscription_value :
    valueFunction (subscription P c) β hβ =
      fun s ↦ valueFunction P β hβ s - c / (1 - (β : ℝ)) := by
  let d := c / (1 - (β : ℝ))
  have hd : d * (1 - (β : ℝ)) = c :=
    div_mul_cancel₀ c (sub_pos.mpr (show (β : ℝ) < 1 from hβ)).ne'
  rw [eq_value_iff]
  funext s
  rw [bellman_sub_const]
  have he (b : B) : score (subscription P c) β (valueFunction P β hβ) s b =
      score P β (valueFunction P β hβ) s b - c := by
    simp only [subscription, score]
    linarith
  obtain ⟨b, hb, eb⟩ := attained (subscription P c) β (valueFunction P β hβ) s
  obtain ⟨a, ha, ea⟩ := attained P β (valueFunction P β hβ) s
  have h₁ := score_le_bellman (subscription P c) β (valueFunction P β hβ) s (a := a) ha
  have h₂ := score_le_bellman P β (valueFunction P β hβ) s (a := b) hb
  rw [he, eb, he] at h₁
  rw [fixed] at ea h₂
  rw [eb, he]
  unfold d at hd
  linarith

/-- The largest installation price justified by committing to the paid
menu instead of remaining with the free menu forever. -/
theorem installation_iff (k : ℝ) (s : S) :
    valueFunction F β hβ s ≤ valueFunction (subscription P c) β hβ s - k ↔
      k ≤ valueFunction P β hβ s - valueFunction F β hβ s - c / (1 - (β : ℝ)) := by
  rw [subscription_value]
  constructor <;> intro h <;> linarith

/-- Always buying is optimal from every state iff the constant fee is
covered everywhere at the gross paid continuation. -/
theorem always_buy_iff :
    valueFunction (optional F P (fun _ ↦ c)) β hβ = valueFunction (subscription P c) β hβ ↔
      ∀ s, c ≤ premium F P β (valueFunction P β hβ) s := by
  rw [subscription_value, eq_value_iff, funext_iff]
  apply forall_congr'
  intro s
  rw [bellman_optional, bellman_sub_const, bellman_sub_const, premium, fixed]
  have hd := div_mul_cancel₀ c (sub_pos.mpr (show (β : ℝ) < 1 from hβ)).ne'
  rw [show valueFunction P β hβ s - (β : ℝ) * (c / (1 - (β : ℝ))) - c =
    valueFunction P β hβ s - c / (1 - (β : ℝ)) by linarith, max_eq_right_iff]
  constructor <;> intro h <;> linarith

section Signals

variable {Θ Y : Type*} [Fintype Θ] [Fintype Y] [Fintype A] [Nonempty A]
  (prior : S → FinDist Θ) (reward : S → Θ → A → ℝ) (row : S → Θ → A → FinDist S)
  (channel : S → Θ → FinDist Y)

/-- A fresh shock is drawn conditional on the observed state. A rule names
one action per report. Use two channels with the same prior, reward and row
in optional to isolate the value of information. -/
def signalMenu : Model S (Y → A) := by
  classical
  exact {
    menu := fun _ ↦ Finset.univ
    available := fun _ ↦ Finset.univ_nonempty
    reward := fun s r ↦ (prior s).expect fun t ↦
      (channel s t).expect fun y ↦ reward s t (r y)
    row := fun s r ↦ FinDist.finMixture (prior s) fun t ↦
      FinDist.finMixture (channel s t) fun y ↦ row s t (r y) }

/-- Reports can be ignored even if the control changes the next state. -/
theorem premium_nonneg_vs_silence (v : S → ℝ) (s : S) :
    0 ≤ premium (signalMenu prior reward row (fun _ _ ↦ FinDist.pure ()))
      (signalMenu prior reward row channel) β v s := by
  obtain ⟨r, _, e⟩ := attained
    (signalMenu prior reward row (fun _ _ ↦ FinDist.pure ())) β v s
  rw [premium, e, sub_nonneg]
  refine le_trans ?_ (score_le_bellman (signalMenu prior reward row channel) β v s
    (a := fun _ ↦ r ()) (by simp [signalMenu]))
  simp only [score, signalMenu, FinDist.expect_finMixture, FinDist.expect_const,
    FinDist.expect_pure, le_refl]

end Signals

end MathEconLib.DynamicProgramming.Acquisition

end
