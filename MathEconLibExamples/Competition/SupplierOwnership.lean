/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Competition.AdoptionBargaining
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Supplier ownership with two sunk investments

A buyer and an AI supplier fund separate, additive adoption projects.
The buyer can salvage q of its project gain on disagreement, the supplier
can salvage 1-q of its own, and workers have no outside gain. All three
bargain after investment. Ownership changes salvage rights, not productivity.
A fixed transfer goes from buyer to supplier. The buyer pays governance costs.

Motivated by Grossman and Hart (1986), *The Costs and Benefits of Ownership*,
and Hart and Moore (1990), *Property Rights and the Nature of the Firm*.
The complementary salvage schedule and separable tasks are modeling choices.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.SupplierOwnership

open SparseIndustry.Substitution.Adoption
open SparseIndustry.Substitution.Adoption.Bargaining

structure Project where
  a : ℝ
  B : ℝ
  c : ℝ
  k : ℝ
  ha : 0 < a
  hB : 0 < B
  hc : 0 ≤ c
  hk : 0 < k

variable (A D : Project) {q x y : ℝ}

def gross (q x y : ℝ) := (1 - q) * x + q * y

/-- All three gross receipts follow from one Nash product on the pooled
residual. Each investor also benefits from the other investor's effort. -/
theorem receipts_iff (hq : q ∈ Set.Icc (0 : ℝ) 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (u v w : ℝ) :
    Nash (gross q x y) (u - q * x) (v - (1 - q) * y) w ↔
      u = share q * x + q * y / 3 ∧
      v = share (1 - q) * y + (1 - q) * x / 3 ∧ w = gross q x y / 3 := by
  have hn : 0 ≤ gross q x y :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hq.2) hx) (mul_nonneg hq.1 hy)
  rw [nash_iff hn]
  unfold share gross
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨by linarith, by linarith, h₃⟩

def invest (q : ℝ) := response A.a A.B A.c A.k q

def efficient := choice A.a A.B A.c A.k 0

def needed := floorShare A.a A.B A.c A.k

def buyer (q f p x y : ℝ) :=
  payoff A.a A.B A.c A.k q x + q * gain D.a D.B y / 3 - f - p

def supplier (q p x y : ℝ) :=
  payoff D.a D.B D.c D.k (1 - q) y + (1 - q) * gain A.a A.B x / 3 + p

/-- No profitable unilateral change in either nonnegative investment. -/
def Equilibrium (q f p x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧
    (∀ z, 0 ≤ z → buyer A D q f p z y ≤ buyer A D q f p x y) ∧
    (∀ z, 0 ≤ z → supplier A D q p x z ≤ supplier A D q p x y)

/-- The sale price p and fixed governance cost f do not affect marginal
incentives. Control rights affect both parties' efforts in opposite directions. -/
theorem equilibrium_iff (hq : q ∈ Set.Icc (0 : ℝ) 1) (f p : ℝ) :
    Equilibrium A D q f p x y ↔ x = invest A q ∧ y = invest D (1 - q) := by
  unfold Equilibrium invest buyer supplier
  rw [← response_iff A.hB A.hc A.hk hq.1,
    ← response_iff D.hB D.hc D.hk (sub_nonneg.mpr hq.2)]
  simp only [sub_le_sub_iff_right, add_le_add_iff_right]
  exact ⟨fun ⟨hx, hy, ha, hd⟩ ↦ ⟨⟨hx, ha⟩, hy, hd⟩,
    fun ⟨⟨hx, ha⟩, hy, hd⟩ ↦ ⟨hx, hy, ha, hd⟩⟩

/-- The full interval of control allocations implementing both efficient efforts. -/
theorem efficient_iff_rights (hq : q ∈ Set.Icc (0 : ℝ) 1) (f p : ℝ) :
    Equilibrium A D q f p (efficient A) (efficient D) ↔
      q ∈ Set.Icc (needed A) (1 - needed D) := by
  rw [equilibrium_iff A D hq]
  change efficient A = invest A q ∧ efficient D = invest D (1 - q) ↔
    needed A ≤ q ∧ q ≤ 1 - needed D
  have ha : invest A q = efficient A ↔ needed A ≤ q :=
    efficient_iff A.hB A.hk hq.1 hq.2
  have hd : invest D (1 - q) = efficient D ↔ needed D ≤ 1 - q :=
    efficient_iff D.hB D.hk (sub_nonneg.mpr hq.2) (sub_le_self _ hq.1)
  rw [eq_comm, ha, eq_comm, hd]
  exact and_congr_right fun _ ↦ by constructor <;> intro h <;> linarith

/-- Dividing control can remove both distortions exactly when the two
minimum claims on the right fit within one unit. -/
theorem implementable_iff (f p : ℝ) :
    (∃ q ∈ Set.Icc (0 : ℝ) 1, Equilibrium A D q f p (efficient A) (efficient D)) ↔
      needed A + needed D ≤ 1 := by
  constructor
  · rintro ⟨q, hq, he⟩
    obtain ⟨ha, hd⟩ := (efficient_iff_rights A D hq f p).mp he
    linarith
  · intro h
    have hq : needed A ∈ Set.Icc (0 : ℝ) 1 := (least_protection A.hB A.hk A.a A.c).1.1
    exact ⟨_, hq, (efficient_iff_rights A D hq f p).mpr ⟨le_rfl, by linarith⟩⟩

def value (x : ℝ) := gain A.a A.B x - spend A.c A.k x

/-- Lost operating savings net of avoided investment expense. -/
def loss (q : ℝ) := value A (efficient A) - value A (invest A q)

theorem loss_nonneg (q : ℝ) : 0 ≤ loss A q := by
  have hz : 0 ≤ invest A q := le_max_left _ _
  have h := ((optimal_iff (a := A.a) A.hB A.hc A.hk (le_refl 0)).mpr rfl).2 _ hz
  unfold loss value gain efficient
  unfold total at h
  linarith

theorem loss_zero_iff (hq : q ∈ Set.Icc (0 : ℝ) 1) : loss A q = 0 ↔ needed A ≤ q := by
  have he : invest A q = efficient A ↔ needed A ≤ q := efficient_iff A.hB A.hk hq.1 hq.2
  rw [← he]
  constructor
  · intro hz
    refine (optimal_iff A.hB A.hc A.hk (le_refl 0)).mp ⟨le_max_left _ _, fun y hy ↦ ?_⟩
    have h := ((optimal_iff (a := A.a) A.hB A.hc A.hk (le_refl 0)).mpr rfl).2 y hy
    unfold loss value gain efficient at hz
    unfold total at h ⊢
    linarith
  · intro h
    unfold loss
    rw [h, sub_self]

def workers (q : ℝ) :=
  gross q (gain A.a A.B (invest A q)) (gain D.a D.B (invest D (1 - q))) / 3

def buyerNet (q f : ℝ) := buyer A D q f 0 (invest A q) (invest D (1 - q))

def supplierNet (q : ℝ) := supplier A D q 0 (invest A q) (invest D (1 - q))

def welfare (q f : ℝ) := value A (invest A q) + value D (invest D (1 - q)) - f

/-- Accounting for the two firms and workers cancels the transfer exactly. -/
theorem accounts (q f p : ℝ) :
    (buyerNet A D q f - p) + (supplierNet A D q + p) + workers A D q = welfare A D q f := by
  unfold buyerNet supplierNet buyer supplier payoff share workers gross welfare value
  ring

/-- Real governance cost and the two investment distortions exhaust the
shortfall from the unconstrained joint benchmark. -/
theorem shortfall (q f : ℝ) :
    value A (efficient A) + value D (efficient D) - welfare A D q f =
      f + loss A q + loss D (1 - q) := by
  unfold welfare loss
  ring

private theorem loss_one : loss A 1 = 0 := by
  have hs : share 1 = 1 := by unfold share; norm_num
  simp [loss, efficient, invest, response, choice, hs]

inductive Mode
  | independent
  | contract
  | acquire

/-- A contract specifies a control split q and costs f. Acquisition costs
g in real resources. Independence has no fixed cost. -/
def surplus (q f g : ℝ) : Mode → ℝ
  | .independent => welfare A D 0 0
  | .contract => welfare A D q f
  | .acquire => welfare A D 1 g

def BestMode (q f g : ℝ) (m : Mode) : Prop :=
  ∀ n, surplus A D q f g n ≤ surplus A D q f g m

/-- Acquisition must beat both independent supplier control and the
available contract. The purchase price is a transfer. -/
theorem acquire_iff (q f g : ℝ) :
    BestMode A D q f g .acquire ↔
      g ≤ min (loss A 0) (f + loss A q + loss D (1 - q)) - loss D 0 := by
  have hi := shortfall A D 0 0
  have ha := shortfall A D 1 g
  have hc := shortfall A D q f
  rw [sub_zero, loss_one D] at hi
  rw [sub_self, loss_one A] at ha
  rw [le_sub_iff_add_le, le_min_iff]
  constructor
  · intro h
    have h₁ := h .independent
    have h₂ := h .contract
    simp only [surplus] at h₁ h₂
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩ m
    cases m <;> simp only [surplus] <;> linarith

theorem contract_iff (q f g : ℝ) :
    BestMode A D q f g .contract ↔
      f ≤ min (loss A 0) (g + loss D 0) - (loss A q + loss D (1 - q)) := by
  have hi := shortfall A D 0 0
  have ha := shortfall A D 1 g
  have hc := shortfall A D q f
  rw [sub_zero, loss_one D] at hi
  rw [sub_self, loss_one A] at ha
  rw [le_sub_iff_add_le, le_min_iff]
  constructor
  · intro h
    have h₁ := h .independent
    have h₂ := h .acquire
    simp only [surplus] at h₁ h₂
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩ m
    cases m <;> simp only [surplus] <;> linarith

theorem independent_iff (q f g : ℝ) :
    BestMode A D q f g .independent ↔
      loss A 0 ≤ min (f + loss A q + loss D (1 - q)) (g + loss D 0) := by
  have hi := shortfall A D 0 0
  have ha := shortfall A D 1 g
  have hc := shortfall A D q f
  rw [sub_zero, loss_one D] at hi
  rw [sub_self, loss_one A] at ha
  rw [le_min_iff]
  constructor
  · intro h
    have h₁ := h .contract
    have h₂ := h .acquire
    simp only [surplus] at h₁ h₂
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩ m
    cases m <;> simp only [surplus] <;> linarith

/-- Both firms weakly prefer the new arrangement at transfer p to
independence. A negative transfer runs from supplier to buyer. -/
def Accept (q f p : ℝ) : Prop :=
  buyerNet A D 0 0 ≤ buyerNet A D q f - p ∧ supplierNet A D 0 ≤ supplierNet A D q + p

theorem price_interval (q f p : ℝ) :
    Accept A D q f p ↔ p ∈ Set.Icc (supplierNet A D 0 - supplierNet A D q)
      (buyerNet A D q f - buyerNet A D 0 0) := by
  rw [Set.mem_Icc]
  unfold Accept
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

/-- Private agreement depends on the change in welfare less the change
in workers' receipts. The supplier's reservation price attains the bound. -/
theorem agreement_iff (q f : ℝ) :
    (∃ p, Accept A D q f p) ↔
      workers A D q - workers A D 0 ≤ welfare A D q f - welfare A D 0 0 := by
  have hi := accounts A D 0 0 0
  have hn := accounts A D q f 0
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨hl, hu⟩ := (price_interval A D q f p).mp hp
    linarith
  · intro h
    exact ⟨_, (price_interval A D q f _).mpr ⟨le_rfl, by linarith⟩⟩


/-- At the equilibrium efforts, adding back investment costs, governance cost
and the fixed transfer recovers exactly the Nash bargain on the residual. -/
theorem settlement (hq : q ∈ Set.Icc (0 : ℝ) 1) (f p : ℝ) :
    let i := invest A q
    let j := invest D (1 - q)
    let X := gain A.a A.B i
    let Y := gain D.a D.B j
    Nash (gross q X Y)
      (buyer A D q f p i j + spend A.c A.k i + f + p - q * X)
      (supplier A D q p i j + spend D.c D.k j - p - (1 - q) * Y)
      (workers A D q) := by
  intro i j X Y
  have hx : 0 ≤ X := gain_nonneg A.hB (show 0 ≤ i from le_max_left _ _)
  have hy : 0 ≤ Y := gain_nonneg D.hB (show 0 ≤ j from le_max_left _ _)
  apply (receipts_iff hq hx hy _ _ _).mpr
  unfold buyer supplier payoff
  dsimp only [X, Y]
  exact ⟨by ring, by ring, rfl⟩

/-- Investment loss before any fixed cost of contract drafting. -/
def distortion (q : ℝ) := loss A q + loss D (1 - q)

/-- Attainment even when no split implements both efficient efforts. -/
theorem best_split :
    ∃ q ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      distortion A D q ≤ distortion A D r := by
  have h : Continuous (distortion A D) := by
    unfold distortion loss value invest response share spend gain
    fun_prop
  obtain ⟨q, hq, hm⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) h.continuousOn
  exact ⟨q, hq, fun _ hr ↦ hm hr⟩

/-- A zero-loss allocation exists exactly when the two required rights fit.
When they do not fit, even the best shared contract has strictly positive loss. -/
theorem minimum_zero_iff (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∀ r ∈ Set.Icc (0 : ℝ) 1, distortion A D q ≤ distortion A D r) :
    distortion A D q = 0 ↔ needed A + needed D ≤ 1 := by
  have hd : 1 - q ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hq.2, sub_le_self _ hq.1⟩
  have hn := loss_nonneg A q
  have hp := loss_nonneg D (1 - q)
  constructor
  · intro h
    unfold distortion at h
    have h₁ := (loss_zero_iff A hq).mp (by linarith)
    have h₂ := (loss_zero_iff D hd).mp (by linarith)
    linarith
  · intro h
    obtain ⟨r, hr, he⟩ := (implementable_iff A D 0 0).mpr h
    obtain ⟨ha, hb⟩ := (efficient_iff_rights A D hr 0 0).mp he
    have hr' : 1 - r ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hr.2, sub_le_self _ hr.1⟩
    have hl := hm r hr
    unfold distortion at hl ⊢
    rw [(loss_zero_iff A hr).mpr ha, (loss_zero_iff D hr').mpr (by linarith)] at hl
    linarith

/-- Once the best split is chosen, the three comparisons also solve the
problem with all possible contracts at the same drafting cost. -/
theorem global_iff (hm : ∀ r ∈ Set.Icc (0 : ℝ) 1, distortion A D q ≤ distortion A D r)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (f g : ℝ) (m : Mode) :
    BestMode A D q f g m ↔ ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ n,
      surplus A D r f g n ≤ surplus A D q f g m := by
  constructor
  · intro h r hr n
    apply le_trans _ (h n)
    cases n with
    | independent => exact le_rfl
    | acquire => exact le_rfl
    | contract =>
      have hl := hm r hr
      unfold distortion at hl
      simp only [surplus]
      linarith [shortfall A D q f, shortfall A D r f]
  · exact fun h ↦ h q hq

def client : Project := ⟨1/4, 2, 0, 2, by norm_num, by norm_num, le_rfl, by norm_num⟩

def vendor : Project :=
  ⟨1/4, 2, 1/2, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- A privately attractive acquisition can destroy surplus even at zero
integration cost. Both firms strictly gain at a price of 5/18. -/
theorem private_reversal :
    buyerNet client vendor 0 0 < buyerNet client vendor 1 0 - 5/18 ∧
    supplierNet client vendor 0 < supplierNet client vendor 1 + 5/18 ∧
    workers client vendor 0 - workers client vendor 1 = 7/72 ∧
    welfare client vendor 0 0 - welfare client vendor 1 0 = 1/72 := by
  norm_num [buyerNet, supplierNet, workers, welfare, buyer, supplier, value,
    invest, response, client, vendor, gross, payoff, share, gain, spend, min_def, max_def]

def balanced : Project := ⟨1/4, 2, 0, 4, by norm_num, by norm_num, le_rfl, by norm_num⟩

/-- With symmetric projects, splitting the right is worth exactly 1/18
relative to either extreme when acquisition is costless. -/
theorem shared_threshold (f : ℝ) :
    BestMode balanced balanced (1/2) f 0 .contract ↔ f ≤ 1/18 := by
  rw [contract_iff]
  have he : min (loss balanced 0) (0 + loss balanced 0) -
      (loss balanced (1/2) + loss balanced (1 - 1/2)) = 1/18 := by
    norm_num [loss, value, efficient, choice, invest, response, balanced,
      share, gain, spend, min_def, max_def]
  rw [he]

end MathEconLibExamples.SupplierOwnership
