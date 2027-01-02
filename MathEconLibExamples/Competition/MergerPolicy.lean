/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Competition.SupplierOwnership
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Worker compensation and corrective merger pricing

Compare a change in control to independent supplier ownership. The buyer
pays the supplier a signed price, the worker group a nonnegative remedy,
and the treasury a signed charge. These are fixed transfers with no real
resource costs or effects on marginal investment incentives. The treasury
is included in social welfare. Workers can withhold consent in the voluntary
benchmark. Participation is weak, so endpoints are feasible.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.SupplierOwnership.MergerPolicy

variable (A D : Project)

/-- Signed worker loss relative to independence. -/
def harm (q : ℝ) := workers A D 0 - workers A D q

def remedy (q : ℝ) := max 0 (harm A D q)

def benefit (q f : ℝ) := welfare A D q f - welfare A D 0 0

/-- Change in combined firm receipts, net of worker payment d and tax t. -/
def room (q f d t : ℝ) :=
  buyerNet A D q f + supplierNet A D q - (buyerNet A D 0 0 + supplierNet A D 0) - d - t

def Protect (q d : ℝ) : Prop := 0 ≤ d ∧ workers A D 0 ≤ workers A D q + d

def Consent (q f d t p : ℝ) : Prop :=
  buyerNet A D 0 0 ≤ buyerNet A D q f - p - d - t ∧
    supplierNet A D 0 ≤ supplierNet A D q + p

def Voluntary (q f : ℝ) : Prop := ∃ d, Protect A D q d ∧ ∃ p, Consent A D q f d 0 p

theorem protect_iff (q d : ℝ) : Protect A D q d ↔ remedy A D q ≤ d := by
  unfold Protect remedy harm
  rw [max_le_iff]
  exact and_congr_right fun _ ↦ by constructor <;> intro h <;> linarith

theorem least_remedy (q : ℝ) : IsLeast {d | Protect A D q d} (remedy A D q) :=
  ⟨(protect_iff A D q _).mpr le_rfl, fun d h ↦ (protect_iff A D q d).mp h⟩

/-- Fixed charges shrink the interval of mutually acceptable prices. -/
theorem price_iff (q f d t p : ℝ) :
    Consent A D q f d t p ↔ p ∈ Set.Icc (supplierNet A D 0 - supplierNet A D q)
      (buyerNet A D q f - buyerNet A D 0 0 - d - t) := by
  rw [Set.mem_Icc]
  unfold Consent
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

theorem consent_iff (q f d t : ℝ) :
    (∃ p, Consent A D q f d t p) ↔ 0 ≤ room A D q f d t := by
  unfold room
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨hl, hu⟩ := (price_iff A D q f d t p).mp hp
    linarith
  · intro h
    exact ⟨_, (price_iff A D q f d t _).mpr ⟨le_rfl, by linarith⟩⟩

theorem accounting (q f d t : ℝ) :
    room A D q f d t = benefit A D q f + harm A D q - d - t := by
  unfold room benefit harm
  linarith [accounts A D q f 0, accounts A D 0 0 0]

/-- Complete interval of firm-funded remedies, including both endpoints. -/
theorem compensation_iff (q f d : ℝ) :
    (Protect A D q d ∧ ∃ p, Consent A D q f d 0 p) ↔
      d ∈ Set.Icc (remedy A D q) (benefit A D q f + harm A D q) := by
  rw [Set.mem_Icc, protect_iff, consent_iff, accounting]
  exact and_congr_right fun _ ↦ by constructor <;> intro h <;> linarith

/-- The part of the worker gain that firms cannot collect with one-way payments. -/
def upside (q : ℝ) := max 0 (-harm A D q)

theorem voluntary_score (q f : ℝ) :
    room A D q f (remedy A D q) 0 = benefit A D q f - upside A D q := by
  rw [accounting]
  unfold remedy upside
  rcases le_total 0 (harm A D q) with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h)]
    linarith
  · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h)]
    linarith

/-- Voluntary protection excludes every harmful change. It can exclude
a beneficial one if workers gain more than the total surplus increase. -/
theorem voluntary_iff (q f : ℝ) : Voluntary A D q f ↔ upside A D q ≤ benefit A D q f := by
  have he : Voluntary A D q f ↔ 0 ≤ room A D q f (remedy A D q) 0 := by
    constructor
    · rintro ⟨d, hd, hp⟩
      have hl := (protect_iff A D q d).mp hd
      have hu := (consent_iff A D q f d 0).mp hp
      unfold room at hu ⊢
      linarith
    · exact fun h ↦ ⟨_, (least_remedy A D q).1, (consent_iff A D q f _ 0).mpr h⟩
  rw [he, voluntary_score, sub_nonneg]

theorem voluntary_when_harmed {q : ℝ} (h : workers A D q ≤ workers A D 0) (f : ℝ) :
    Voluntary A D q f ↔ welfare A D 0 0 ≤ welfare A D q f := by
  have hn : 0 ≤ harm A D q := sub_nonneg.mpr h
  rw [voluntary_iff, upside, max_eq_left (neg_nonpos.mpr hn), benefit, sub_nonneg]

/-- Tax net of compensation already paid. Negative values are subsidies. -/
def charge (q d : ℝ) := harm A D q - d

theorem corrected (q f d : ℝ) :
    room A D q f d (charge A D q d) = benefit A D q f := by
  rw [accounting, charge]
  ring

theorem corrected_consent (q f d : ℝ) :
    (∃ p, Consent A D q f d (charge A D q d) p) ↔
      welfare A D 0 0 ≤ welfare A D q f := by
  rw [consent_iff, corrected, benefit, sub_nonneg]

/-- Exact implementation at every additional fixed hurdle h determines
the charge uniquely. A single yes/no decision need not determine it. -/
theorem unique_charge (q f d t : ℝ) :
    (∀ h : ℝ, h ≤ room A D q f d t ↔ h ≤ benefit A D q f) ↔ t = charge A D q d := by
  constructor
  · intro h
    have he := le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)
    rw [accounting] at he
    unfold charge
    linarith
  · rintro rfl h
    rw [corrected]

/-- The least public funding for unanimous participation can differ
from the subsidy that makes the firms internalize the entire worker gain. -/
theorem least_subsidy (q f : ℝ) :
    IsLeast {s : ℝ | 0 ≤ s ∧ ∃ d, Protect A D q d ∧ ∃ p, Consent A D q f d (-s) p}
      (max 0 (upside A D q - benefit A D q f)) := by
  let s := max 0 (upside A D q - benefit A D q f)
  have hl : upside A D q - benefit A D q f ≤ s := le_max_right _ _
  have hv := voluntary_score A D q f
  unfold room at hv
  constructor
  · refine ⟨le_max_left _ _, _, (least_remedy A D q).1,
      (consent_iff A D q f _ (-s)).mpr ?_⟩
    unfold room
    linarith
  · rintro t ⟨ht, d, hd, hp⟩
    have hr := (protect_iff A D q d).mp hd
    have hm := (consent_iff A D q f d (-t)).mp hp
    unfold room at hm
    exact max_le ht (by linarith)

/-- Which rights and real costs correspond to a mode? -/
def control (q : ℝ) : Mode → ℝ
  | .independent => 0
  | .contract => q
  | .acquire => 1

def expense (f g : ℝ) : Mode → ℝ
  | .independent => 0
  | .contract => f
  | .acquire => g

/-- The two firms' combined gain under a remedy and tax schedule.
Both are fixed before effort choices, conditional on the governance mode. -/
def score (q f g : ℝ) (d t : Mode → ℝ) (m : Mode) :=
  room A D (control q m) (expense f g m) (d m) (t m)

def afterTax (q f g : ℝ) (d : Mode → ℝ) :=
  score A D q f g d (fun m ↦ charge A D (control q m) (d m))

def afterConsent (q f g : ℝ) :=
  score A D q f g (fun m ↦ remedy A D (control q m)) (fun _ ↦ 0)

theorem score_corrected (q f g : ℝ) (d : Mode → ℝ) (m : Mode) :
    afterTax A D q f g d m = surplus A D q f g m - welfare A D 0 0 := by
  rw [afterTax, score, corrected, benefit]
  cases m <;> rfl

/-- The entire optimal set, including ties, agrees across all contract
splits, even if direct worker payments depend on the choice of contract. -/
theorem global_corrected_iff (q f g : ℝ) (d : ℝ → Mode → ℝ) (m : Mode) :
    (∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ n,
      afterTax A D r f g (d r) n ≤ afterTax A D q f g (d q) m) ↔
    (∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ n,
      surplus A D r f g n ≤ surplus A D q f g m) := by
  simp only [score_corrected, sub_le_sub_iff_right]

/-- Test all contracts by the three-mode comparison at a best split. -/
theorem implements_best {q : ℝ} (f g : ℝ) (d : ℝ → Mode → ℝ) (m : Mode)
    (hm : ∀ r ∈ Set.Icc (0 : ℝ) 1, distortion A D q ≤ distortion A D r)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ n,
      afterTax A D r f g (d r) n ≤ afterTax A D q f g (d q) m) ↔
      BestMode A D q f g m := by
  rw [global_corrected_iff, global_iff A D hm hq]

theorem score_consent (q f g : ℝ) (m : Mode) :
    afterConsent A D q f g m =
      surplus A D q f g m - welfare A D 0 0 - upside A D (control q m) := by
  rw [afterConsent, score, voluntary_score, benefit]
  cases m <;> rfl

/-- A proposed efficient mode survives voluntary worker protection iff
each welfare advantage covers its extra uncollectible worker gain. -/
theorem global_voluntary_iff (q f g : ℝ) (m : Mode) :
    (∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ n,
      afterConsent A D r f g n ≤ afterConsent A D q f g m) ↔
    (∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ n, upside A D (control q m) - upside A D (control r n) ≤
      surplus A D q f g m - surplus A D r f g n) := by
  refine forall_congr' fun r ↦ forall_congr' fun _ ↦ forall_congr' fun n ↦ ?_
  rw [score_consent, score_consent]
  constructor <;> intro h <;> linarith

/-- If workers weakly lose at the proposed social optimum, it is privately
optimal under voluntary protection even if workers gain elsewhere. -/
theorem voluntary_restores {q f g : ℝ} {m : Mode}
    (hm : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ n, surplus A D r f g n ≤ surplus A D q f g m)
    (h : workers A D (control q m) ≤ workers A D 0) :
    ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ n,
      afterConsent A D r f g n ≤ afterConsent A D q f g m := by
  apply (global_voluntary_iff A D q f g m).mpr
  intro r hr n
  have hz : upside A D (control q m) = 0 := max_eq_left (neg_nonpos.mpr (sub_nonneg.mpr h))
  have hn : 0 ≤ upside A D (control r n) := le_max_left _ _
  linarith [hm r hr n]


/-- The acquisition in private_reversal cannot pay the minimum remedy.
Its private gain falls short by precisely the destroyed surplus. -/
theorem harmful_deal :
    remedy client vendor 1 = 7/72 ∧ room client vendor 1 0 0 0 = 1/12 ∧
      ¬ Voluntary client vendor 1 0 := by
  have hh : harm client vendor 1 = 7/72 := private_reversal.2.2.1
  have hw : benefit client vendor 1 0 = -(1/72) := by
    unfold benefit
    linarith [private_reversal.2.2.2]
  rw [remedy, accounting, voluntary_iff, upside, hh, hw]
  norm_num

private theorem swap_workers : workers A D 1 = workers D A 0 := by
  simp [workers, gross]

private theorem swap_welfare : welfare A D 1 0 = welfare D A 0 0 := by
  simp [welfare, add_comm]

/-- Exchanging buyer and supplier reverses the external effect. Worker
consent alone cannot unlock the efficient acquisition. The least subsidy
for agreement is 1/12, while full marginal correction pays 7/72. -/
theorem beneficial_deal :
    benefit vendor client 1 0 = 1/72 ∧ remedy vendor client 1 = 0 ∧
      ¬ Voluntary vendor client 1 0 ∧ charge vendor client 1 0 = -(7/72) ∧
      IsLeast {s : ℝ | 0 ≤ s ∧ ∃ d, Protect vendor client 1 d ∧
        ∃ p, Consent vendor client 1 0 d (-s) p} (1/12) := by
  have hh : harm vendor client 1 = -(7/72) := by
    unfold harm
    rw [swap_workers vendor client, ← swap_workers client vendor]
    linarith [private_reversal.2.2.1]
  have hw : benefit vendor client 1 0 = 1/72 := by
    unfold benefit
    rw [swap_welfare vendor client, ← swap_welfare client vendor]
    exact private_reversal.2.2.2
  have hs := least_subsidy vendor client 1 0
  rw [upside, hh, hw] at hs
  refine ⟨hw, ?_, ?_, ?_, ?_⟩
  · rw [remedy, hh]
    norm_num
  · rw [voluntary_iff, upside, hh, hw]
    norm_num
  · rw [charge, hh, sub_zero]
  · convert hs using 1
    norm_num

end MathEconLibExamples.SupplierOwnership.MergerPolicy
