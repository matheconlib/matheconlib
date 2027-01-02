/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Competition.CoordinatedFunding
import Mathlib.Tactic.Linarith

/-!
# Truthful procurement of a discovery

Fix the reports of all other labs. A risk-neutral lab reports a nonnegative
cost before a verifiable success with public probability p. The only transfer
is a prize upon success of a funded lab. The real resource constraint is fixed
independently of the report. The cash cap here is for this lab.

The threshold-payment argument specializes single-parameter procurement
(Myerson, 1981, and Singer, 2010). Welfare is measured relative to the best
portfolio excluding this lab. The last section derives the threshold from
the heterogeneous portfolio problem.
-/

@[expose] public section

namespace MathEconLibExamples.TruthfulFunding

/-- Deterministic selection and a conditional prize, indexed by reported cost. -/
structure Rule where
  fund : ℝ → Prop
  prize : ℝ → ℝ

namespace Rule

variable (A : Rule) (p v B : ℝ)

/-- Net payoff at true cost c and report b. A rejected lab earns zero. -/
noncomputable def utility (c b : ℝ) : ℝ := by
  classical
  exact if A.fund b then A.prize b * p - c else 0

/-- Incentives hold pointwise for every nonnegative true cost and report. -/
def Truthful := ∀ c, 0 ≤ c → ∀ b, 0 ≤ b → A.utility p c b ≤ A.utility p c c

/-- Voluntary participation in expectation before research begins. -/
def Voluntary := ∀ c, 0 ≤ c → 0 ≤ A.utility p c c

/-- Nonnegative payments affordable even on success. -/
def Cash := ∀ c, 0 ≤ c → A.fund c → 0 ≤ A.prize c ∧ A.prize c ≤ B

/-- Allow either efficient decision at exactly the threshold. -/
def Efficient := ∀ c, 0 ≤ c → (A.fund c → c ≤ v) ∧ (c < v → A.fund c)

/-- Gain over the optimized outside portfolio. -/
noncomputable def gain (c : ℝ) : ℝ := by
  classical
  exact if A.fund c then v - c else 0

/-- Pay a fixed success prize whose expectation is the cutoff. -/
noncomputable def posted (p k : ℝ) : Rule where
  fund b := b ≤ k
  prize _ := k / p

variable {A p v B} {c k : ℝ}

theorem posted_payoff (hp : 0 < p) (k c : ℝ) :
    (posted p k).utility p c c = max 0 (k - c) := by
  by_cases h : c ≤ k
  · simp [utility, posted, h, div_mul_cancel₀ _ hp.ne']
  · simp [utility, posted, h, max_eq_left (sub_nonpos.mpr (le_of_not_ge h))]

theorem posted_truthful (hp : 0 < p) (k : ℝ) : (posted p k).Truthful p := by
  intro c _ b _
  rw [posted_payoff hp]
  by_cases h : b ≤ k
  · simp [utility, posted, h, div_mul_cancel₀ _ hp.ne']
  · simp [utility, posted, h]

theorem posted_voluntary (hp : 0 < p) (k : ℝ) : (posted p k).Voluntary p := by
  intro c _
  rw [posted_payoff hp]
  exact le_max_left _ _

/-- With nonnegative reports, even a negative cutoff is harmless since
there are no selected labs in that case. -/
theorem posted_cash (hp : 0 < p) (hk : k ≤ B * p) : (posted p k).Cash B := by
  intro c hc h
  exact ⟨div_nonneg (hc.trans h) hp.le, (div_le_iff₀ hp).mpr hk⟩

/-- Every winning bid has the same expected payment. -/
theorem same_payment (ht : A.Truthful p) {b : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b)
    (fc : A.fund c) (fb : A.fund b) : A.prize c * p = A.prize b * p := by
  have x := ht c hc b hb
  have y := ht b hb c hc
  simp only [utility, ite_eq_left fc, ite_eq_left fb] at x y
  linarith

/-- Deviations by types just below and above the cutoff pin down the prize.
A winning tie at zero is included. -/
theorem critical (ht : A.Truthful p) (hr : A.Voluntary p) (he : A.Efficient v)
    (hc : 0 ≤ c) (fc : A.fund c) : A.prize c * p = v := by
  have hv := hc.trans ((he c hc).1 fc)
  have ir := hr c hc
  simp only [utility, ite_eq_left fc] at ir
  let b := (A.prize c * p + v) / 2
  have hb : 0 ≤ b := by unfold b; linarith
  apply le_antisymm
  · by_contra! high
    have lose : ¬ A.fund b := fun f ↦ (show v < b by unfold b; linarith).not_ge
      ((he b hb).1 f)
    have dev := ht b hb c hc
    simp only [utility, ite_eq_left fc, ite_eq_right lose] at dev
    unfold b at dev
    linarith
  · by_contra! low
    have win := (he b hb).2 (by unfold b; linarith)
    have eq := same_payment ht hc hb fc win
    have ir' := hr b hb
    simp only [utility, ite_eq_left win, ← eq] at ir'
    unfold b at ir'
    linarith

/-- Exact cash requirement across the entire nonnegative cost domain. -/
theorem coexist_iff (hp : 0 < p) (hb : 0 ≤ B) :
    (∃ A : Rule, A.Truthful p ∧ A.Voluntary p ∧ A.Efficient v ∧ A.Cash B) ↔
      v ≤ B * p := by
  constructor
  · rintro ⟨R, ht, hr, he, hc⟩
    by_cases h : 0 < v
    · have win := (he 0 le_rfl).2 h
      rw [← critical ht hr he le_rfl win]
      exact mul_le_mul_of_nonneg_right (hc 0 le_rfl win).2 hp.le
    · exact (le_of_not_gt h).trans (mul_nonneg hb hp.le)
  · intro h
    exact ⟨posted p v, posted_truthful hp v, posted_voluntary hp v,
      fun _ _ ↦ ⟨id, fun l ↦ l.le⟩, posted_cash hp h⟩

private theorem won (v : ℝ) (f : A.fund c) : A.gain v c = v - c := by
  simp [gain, f]

private theorem lost (v : ℝ) (f : ¬ A.fund c) : A.gain v c = 0 := by
  simp [gain, f]

private theorem below (p v : ℝ) (h : c ≤ k) : (posted p k).gain v c = v - c :=
  won (A := posted p k) v h

private theorem above (p v : ℝ) (h : ¬ c ≤ k) : (posted p k).gain v c = 0 :=
  lost (A := posted p k) v h

/-- The capped cutoff attains the largest possible gain at each cost, even
against rules constrained only by participation and cash. -/
theorem capped_best (hp : 0 < p) (hr : A.Voluntary p) (hb : A.Cash B) (hc : 0 ≤ c) :
    A.gain v c ≤ (posted p (min v (B * p))).gain v c := by
  by_cases h : c ≤ min v (B * p)
  · have hv := (le_min_iff.mp h).1
    rw [below p v h]
    by_cases f : A.fund c
    · exact (won v f).le
    · rw [lost v f]
      exact sub_nonneg.mpr hv
  · rw [above p v h]
    by_cases f : A.fund c
    · have ir := hr c hc
      simp only [utility, ite_eq_left f] at ir
      have lim := mul_le_mul_of_nonneg_right (hb c hc f).2 hp.le
      have hv : v ≤ c := le_of_not_gt fun l ↦ h (le_min l.le (by linarith))
      rw [won v f]
      exact sub_nonpos.mpr hv
    · exact (lost v f).le

/-- Sharp uniform loss for the capped rule. The supremum need not be attained. -/
theorem regret_iff (hp : 0 < p) (hb : 0 ≤ B) (v D : ℝ) :
    (∀ c, 0 ≤ c → max 0 (v - c) - (posted p (min v (B * p))).gain v c ≤ D) ↔
      max 0 (v - B * p) ≤ D := by
  have z := mul_nonneg hb hp.le
  constructor
  · intro bound
    have nonneg : 0 ≤ D := by
      have h := bound (B * p + 1) (by linarith)
      have n : ¬ B * p + 1 ≤ min v (B * p) :=
        fun l ↦ (show B * p < B * p + 1 by linarith).not_ge (le_min_iff.mp l).2
      rw [above p v n, sub_zero] at h
      exact (le_max_left _ _).trans h
    refine max_le nonneg ?_
    by_contra! bad
    let b := (B * p + (v - D)) / 2
    have h := bound b (by unfold b; linarith)
    have n : ¬ b ≤ min v (B * p) := fun l ↦
      (show B * p < b by unfold b; linarith).not_ge (le_min_iff.mp l).2
    rw [above p v n, sub_zero, max_le_iff] at h
    unfold b at h
    linarith [h.2]
  · intro h c _
    obtain ⟨h0, hv⟩ := max_le_iff.mp h
    by_cases l : c ≤ min v (B * p)
    · have hc := (le_min_iff.mp l).1
      rw [below p v l, max_eq_right (sub_nonneg.mpr hc), sub_self]
      exact h0
    · rw [above p v l, sub_zero, max_le_iff]
      refine ⟨h0, ?_⟩
      by_contra! bad
      exact l (le_min (by linarith) (by linarith))

/-- A uniform loss bound is attainable by some truthful, voluntary,
cash-feasible mechanism exactly at or above the capped rule's bound. -/
theorem minimax (hp : 0 < p) (hb : 0 ≤ B) (v D : ℝ) :
    (∃ R : Rule, R.Truthful p ∧ R.Voluntary p ∧ R.Cash B ∧
      ∀ c, 0 ≤ c → max 0 (v - c) - R.gain v c ≤ D) ↔ max 0 (v - B * p) ≤ D := by
  rw [← regret_iff hp hb]
  constructor
  · rintro ⟨R, _, hr, cash, bound⟩ c hc
    exact (sub_le_sub_left (capped_best hp hr cash hc) _).trans (bound c hc)
  · intro bound
    exact ⟨_, posted_truthful hp _, posted_voluntary hp _,
      posted_cash hp (min_le_right _ _), bound⟩

end Rule

open FieldPortfolio

variable {L F : Type*} [Fintype L] [Fintype F] [DecidableEq F] (M : Market L F)

/-- Value of the best funded branch before the lab's own cost, less
the best exclusion branch. -/
noncomputable def cutoff (i : L) := M.cost i + M.gap i

variable [DecidableEq L]

/-- A report changes the lab's cost alone, leaving public resource use fixed. -/
noncomputable def report (i : L) (b : ℝ) : Market L F :=
  { M with cost := Function.update M.cost i b }

omit [Fintype L] in
private theorem reprice (i : L) (b : ℝ) (s : Finset L) :
    (report M i b).surplus s = M.surplus s + (if i ∈ s then M.cost i - b else 0) := by
  have same (j : L) (hj : j ≠ i) : (report M i b).cost j = M.cost j :=
    Function.update_of_ne hj _ _
  have fail : (report M i b).failure s = M.failure s := rfl
  unfold Market.surplus
  rw [fail, show (report M i b).H = M.H from rfl]
  by_cases hi : i ∈ s
  · have e : ∑ j ∈ s.erase i, (report M i b).cost j = ∑ j ∈ s.erase i, M.cost j :=
      Finset.sum_congr rfl fun j hj ↦ same j (Finset.mem_erase.mp hj).1
    have own : (report M i b).cost i = b := Function.update_self _ _ _
    rw [ite_eq_left hi, ← Finset.sum_erase_add s (report M i b).cost hi,
      ← Finset.sum_erase_add s M.cost hi, e, own]
    linarith
  · have e : ∑ j ∈ s, (report M i b).cost j = ∑ j ∈ s, M.cost j :=
      Finset.sum_congr rfl fun j hj ↦ same j fun h ↦ hi (h ▸ hj)
    rw [ite_eq_right hi, e, add_zero]

/-- The critical value is invariant under any own report. -/
theorem cutoff_report (h : M.Regular) (i : L) (b : ℝ) :
    cutoff (report M i b) i = cutoff M i := by
  have branch (P : Finset L → Prop) (d : ℝ) (ex : ∃ s, M.Fits s ∧ P s)
      (shift : ∀ s, P s → (report M i b).surplus s = M.surplus s + d) :
      (report M i b).best P = M.best P + d := by
    obtain ⟨s, fs, ps, es, ms⟩ := M.attained ex
    obtain ⟨t, ft, pt, et, mt⟩ := (report M i b).attained (P := P) ex
    rw [← et, ← es]
    have upper := ms t ft pt
    have lower := mt s fs ps
    rw [shift s ps] at lower
    exact le_antisymm (by rw [shift t pt]; exact add_le_add_left upper _) lower
  have yes := branch (fun s ↦ i ∈ s) (M.cost i - b)
    ⟨{i}, by simpa [Market.Fits] using h.fits i, by simp⟩
    (fun s hs ↦ by rw [reprice, ite_eq_left hs])
  have no := branch (fun s ↦ i ∉ s) 0
    ⟨∅, by simpa [Market.Fits] using h.budget, by simp⟩
    (fun s hs ↦ by rw [reprice, ite_eq_right hs])
  have own : (report M i b).cost i = b := Function.update_self _ _ _
  unfold cutoff Market.gap
  rw [yes, no, own]
  linarith

/-- The posted allocation selects a lab exactly when some globally
efficient portfolio at the reported cost contains it. -/
theorem fund_report (h : M.Regular) (i : L) (b : ℝ) :
    (∃ s, (report M i b).Optimal s ∧ i ∈ s) ↔ b ≤ cutoff M i := by
  have yes : ∃ s, M.Fits s ∧ i ∈ s :=
    ⟨{i}, by simpa [Market.Fits] using h.fits i, by simp⟩
  have no : ∃ s, M.Fits s ∧ i ∉ s :=
    ⟨∅, by simpa [Market.Fits] using h.budget, by simp⟩
  rw [(report M i b).fund_iff (P := fun s ↦ i ∈ s) yes no, ← cutoff_report M h i b]
  have own : (report M i b).cost i = b := Function.update_self _ _ _
  unfold cutoff Market.gap
  rw [own, le_add_iff_nonneg_right, sub_nonneg]

/-- Any globally efficient tie-breaking rule must include strictly
profitable labs. The same optimum can therefore be used for all labs. -/
theorem required_report (h : M.Regular) (i : L) (b : ℝ) :
    (∀ s, (report M i b).Optimal s → i ∈ s) ↔ b < cutoff M i := by
  have yes : ∃ s, M.Fits s ∧ i ∈ s :=
    ⟨{i}, by simpa [Market.Fits] using h.fits i, by simp⟩
  have no : ∃ s, M.Fits s ∧ i ∉ s :=
    ⟨∅, by simpa [Market.Fits] using h.budget, by simp⟩
  rw [(report M i b).required_iff (P := fun s ↦ i ∈ s) yes no, ← cutoff_report M h i b]
  have own : (report M i b).cost i = b := Function.update_self _ _ _
  unfold cutoff Market.gap
  rw [own, lt_add_iff_pos_right, sub_pos]

/-- Hold all other reports fixed. The planner chooses a single efficient
portfolio at each report, with arbitrary tie-breaking. -/
noncomputable def pivot (i : L) (choose : ℝ → Finset L) : Rule where
  fund b := i ∈ choose b
  prize _ := cutoff M i / M.chance i

private theorem pivot_pay (h : M.Regular) (i : L) (choose : ℝ → Finset L) (c b : ℝ) :
    (pivot M i choose).utility (M.chance i) c b =
      if i ∈ choose b then cutoff M i - c else 0 := by
  classical
  simp [Rule.utility, pivot, div_mul_cancel₀ _ (h.possible i).ne']

/-- Coordinated efficient selection is truthful and individually rational.
Its rent equals the optimized advantage of inclusion when positive. -/
theorem pivot_spec (h : M.Regular) (i : L) (choose : ℝ → Finset L)
    (opt : ∀ b, 0 ≤ b → (report M i b).Optimal (choose b)) :
    (pivot M i choose).Truthful (M.chance i) ∧
    (pivot M i choose).Voluntary (M.chance i) ∧
    (pivot M i choose).Efficient (cutoff M i) ∧
    ∀ c, 0 ≤ c → (pivot M i choose).utility (M.chance i) c c = max 0 (cutoff M i - c) := by
  have ok (c : ℝ) (hc : 0 ≤ c) : (i ∈ choose c → c ≤ cutoff M i) ∧
      (c < cutoff M i → i ∈ choose c) :=
    ⟨fun f ↦ (fund_report M h i c).mp ⟨_, opt c hc, f⟩,
      fun l ↦ (required_report M h i c).mpr l _ (opt c hc)⟩
  have rent (c : ℝ) (hc : 0 ≤ c) :
      (pivot M i choose).utility (M.chance i) c c = max 0 (cutoff M i - c) := by
    rw [pivot_pay M h]
    split
    next f => exact (max_eq_right (sub_nonneg.mpr ((ok c hc).1 f))).symm
    next f => exact (max_eq_left (sub_nonpos.mpr (le_of_not_gt (mt (ok c hc).2 f)))).symm
  refine ⟨?_, fun c hc ↦ (rent c hc).symm ▸ le_max_left _ _, ok, rent⟩
  intro c hc b _
  rw [rent c hc, pivot_pay M h]
  split
  · exact le_max_right _ _
  · exact le_max_left _ _

omit [DecidableEq L] in
/-- For a common selected portfolio s, apply the single-lab argument to
each winner with other bids fixed. With simultaneous success possible the
hard reserve is pinned down, including for alternative truthful rules. -/
theorem portfolio_cash (h : M.Regular) (s : Finset L) (R : L → Rule)
    (spec : ∀ i ∈ s, (R i).Truthful (M.chance i) ∧ (R i).Voluntary (M.chance i) ∧
      (R i).Efficient (cutoff M i) ∧ (R i).fund (M.cost i)) (B : ℝ) :
    (∀ win, Market.payout (fun i ↦ (R i).prize (M.cost i)) s win ≤ B) ↔
      (∑ i ∈ s, cutoff M i / M.chance i) ≤ B := by
  have eq (i) (hi : i ∈ s) : (R i).prize (M.cost i) = cutoff M i / M.chance i := by
    obtain ⟨ht, hr, he, f⟩ := spec i hi
    exact (eq_div_iff (h.possible i).ne').mpr
      (Rule.critical ht hr he (h.positive i).le f)
  constructor
  · intro cap
    have a := cap (fun _ ↦ true)
    simp only [Market.payout, ↓reduceIte] at a
    exact le_trans (Finset.sum_le_sum fun i hi ↦ (eq i hi).symm.le) a
  · intro cap win
    refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_) cap
    split
    · exact (eq i hi).le
    · obtain ⟨_, _, he, f⟩ := spec i hi
      exact div_nonneg ((h.positive i).le.trans ((he _ (h.positive i).le).1 f))
        (h.possible i).le

end MathEconLibExamples.TruthfulFunding
