/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Energy.ELCC
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Storage dispatch and firm retirement on a chronological trace

Each step is one hour. Positive grid injection discharges the store. State is
deliverable MWh, so charging by one MW adds the round-trip efficiency in MWh.
A fixed initial stock is available and terminal stock has no salvage value or target.
The objective is total unserved energy, with no price weights or network limits.

Greedy dispatch covers the current deficit or absorbs the current surplus up to
physical limits. Two prefix comparisons suffice for optimality even against foresight:
cumulative shortfall, and cumulative shortfall minus remaining deliverable stock.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.FirmCapacity

/-- Grid-side MW bounds, deliverable MWh and round-trip efficiency. -/
structure Battery where
  charge : ℝ
  discharge : ℝ
  energy : ℝ
  η : ℝ
  charge_nonneg : 0 ≤ charge
  discharge_nonneg : 0 ≤ discharge
  energy_nonneg : 0 ≤ energy
  efficiency : η ∈ Set.Ioc 0 1

namespace Battery

variable (B : Battery) {s t a b z u : ℝ} {n : ℕ}

/-- Deliverable stock after signed injection u. -/
def after (s u : ℝ) : ℝ := s - max u (B.η * u)

/-- Both power ratings and the resulting state of charge must be respected. -/
def Allowed (s u : ℝ) : Prop :=
  u ∈ Set.Icc (-B.charge) B.discharge ∧ B.after s u ∈ Set.Icc 0 B.energy

/-- Clip the current deficit to the feasible injection interval. -/
def dispatch (s z : ℝ) : ℝ :=
  max (max (-B.charge) ((s - B.energy) / B.η)) (min z (min B.discharge s))

theorem dispatch_allowed (hs : s ∈ Set.Icc 0 B.energy) (z : ℝ) :
    B.Allowed s (B.dispatch s z) := by
  have hp := B.efficiency.1
  have hl : max (-B.charge) ((s - B.energy) / B.η) ≤ 0 :=
    max_le (neg_nonpos.mpr B.charge_nonneg) (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hs.2) hp.le)
  have hu : B.dispatch s z ≤ s :=
    max_le (hl.trans hs.1) ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨⟨(le_max_left _ _).trans (le_max_left _ _),
    max_le (hl.trans B.discharge_nonneg) ((min_le_right _ _).trans (min_le_left _ _))⟩,
    sub_nonneg.mpr (max_le hu ?_), ?_⟩
  · exact (mul_le_mul_of_nonneg_left hu hp.le).trans
      (mul_le_of_le_one_left hs.1 B.efficiency.2)
  · have h : (s - B.energy) / B.η ≤ B.dispatch s z :=
      (le_max_right _ _).trans (le_max_left _ _)
    unfold after
    linarith only [(div_le_iff₀ hp).mp h, le_max_right (B.dispatch s z) (B.η * B.dispatch s z)]

private theorem step (hs : s ∈ Set.Icc 0 B.energy) (hu : B.Allowed t u)
    (hab : a ≤ b) (hst : a - s ≤ b - t) (z : ℝ) :
    let v := B.dispatch s z
    let x := a + max (z - v) 0
    let y := b + max (z - u) 0
    x ≤ y ∧ x - B.after s v ≤ y - B.after t u := by
  let v := B.dispatch s z
  have hp := B.efficiency.1
  have he := B.efficiency.2
  have h1 := le_max_left (z - u) (0 : ℝ)
  have h2 := le_max_right (z - u) (0 : ℝ)
  have h3 := le_max_left u (B.η * u)
  have h4 := le_max_right u (B.η * u)
  have ht : max u (B.η * u) ≤ t := sub_nonneg.mp hu.2.1
  have hv : min z (min B.discharge s) ≤ v := le_max_right _ _
  have hlow : max (-B.charge) ((s - B.energy) / B.η) ≤ 0 :=
    max_le (neg_nonpos.mpr B.charge_nonneg)
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.2) hp.le)
  constructor
  · change a + max (z - v) 0 ≤ _
    rcases min_le_iff.mp hv with h | h
    · rw [max_eq_right (sub_nonpos.mpr h)]
      linarith only [hab, h2]
    · rcases min_le_iff.mp h with h | h
      · exact add_le_add hab (max_le_max (by linarith only [hu.1.2, h]) le_rfl)
      · rcases le_total z v with hz | hz
        · rw [max_eq_right (sub_nonpos.mpr hz)]
          linarith only [hab, h2]
        rw [max_eq_left (sub_nonneg.mpr hz)]
        linarith only [h, hst, h1, h3, ht]
  · change a + max (z - v) 0 - (s - max v (B.η * v)) ≤
      b + max (z - u) 0 - (t - max u (B.η * u))
    rcases le_total 0 z with hz | hz
    · have hv0 : 0 ≤ v := (le_min hz (le_min B.discharge_nonneg hs.1)).trans hv
      have hvz : v ≤ z := max_le (hlow.trans hz) (min_le_left _ _)
      rw [max_eq_left (sub_nonneg.mpr hvz), max_eq_left (mul_le_of_le_one_left hv0 he)]
      linarith only [hst, h1, h3]
    · have hv0 : v ≤ 0 := max_le hlow ((min_le_left _ _).trans hz)
      have hvz : z ≤ v := (le_min le_rfl (hz.trans (le_min B.discharge_nonneg hs.1))).trans hv
      rw [max_eq_right (sub_nonpos.mpr hvz), max_eq_right (le_mul_of_le_one_left hv0 he)]
      have hη := mul_le_mul_of_nonneg_left hu.1.1 hp.le
      have hηz := mul_le_mul_of_nonneg_left h1 hp.le
      have hηm := mul_le_of_le_one_left h2 he
      have hc := hu.2.2
      unfold after at hc
      have hb := div_mul_cancel₀ (s - B.energy) hp.ne'
      unfold v dispatch
      rw [min_eq_left (hz.trans (le_min B.discharge_nonneg hs.1))]
      rcases max_choice (max (-B.charge) ((s - B.energy) / B.η)) z with h | h
      · rw [h]
        rcases max_choice (-B.charge) ((s - B.energy) / B.η) with h' | h'
        · rw [h']
          linarith only [hst, hη, h4, h2]
        · rw [h']
          linarith only [hb, hc, hab, h2]
      · rw [h]
        linarith only [hst, hηz, hηm, h4]

/-- A chronological injection trace, starting from a separately checked initial stock. -/
def Valid : {n : ℕ} → ℝ → (Fin n → ℝ) → Prop
  | 0, _, _ => True
  | _ + 1, s, g => B.Allowed s (g 0) ∧ Valid (B.after s (g 0)) (fun i ↦ g i.succ)

/-- Causal schedule for net loads d and remaining firm generation k. -/
def schedule : {n : ℕ} → ℝ → (Fin n → ℝ) → ℝ → Fin n → ℝ
  | 0, _, _, _ => Fin.elim0
  | _ + 1, s, d, k =>
    let v := B.dispatch s (d 0 - k)
    Fin.cons v (schedule (B.after s v) (fun i ↦ d i.succ) k)

theorem schedule_valid (hs : s ∈ Set.Icc 0 B.energy) (d : Fin n → ℝ) (k : ℝ) :
    B.Valid s (B.schedule s d k) := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    simp only [Valid, schedule, Fin.cons_zero, Fin.cons_succ]
    exact ⟨B.dispatch_allowed hs _, ih (B.dispatch_allowed hs _).2 _⟩

variable {B}

/-- Total unmet MWh with the injection trace g. -/
def loss (d g : Fin n → ℝ) (k : ℝ) : ℝ :=
  unserved (fun _ ↦ 1) (fun i ↦ d i - g i) k

private theorem loss_succ (d g : Fin (n + 1) → ℝ) (k : ℝ) :
    loss d g k = max (d 0 - k - g 0) 0 +
      loss (fun i : Fin n ↦ d i.succ) (fun i ↦ g i.succ) k := by
  unfold loss unserved
  rw [Fin.sum_univ_succ, one_mul, sub_right_comm (d 0)]

private theorem compare_loss (hs : s ∈ Set.Icc 0 B.energy) {g : Fin n → ℝ}
    (hg : B.Valid t g) (hab : a ≤ b) (hst : a - s ≤ b - t) (d : Fin n → ℝ) (k : ℝ) :
    a + loss d (B.schedule s d k) k ≤ b + loss d g k := by
  induction n generalizing s t a b with
  | zero => simpa [loss, unserved] using hab
  | succ n ih =>
    rw [loss_succ, loss_succ d g, ← add_assoc, ← add_assoc]
    simp only [schedule, Fin.cons_zero, Fin.cons_succ]
    rw [Valid] at hg
    have h := B.step hs hg.1 hab hst (d 0 - k)
    exact ih (B.dispatch_allowed hs _).2 hg.2 h.1 h.2 _

/-- No feasible schedule, even with future loads known, serves more energy. -/
theorem optimal (hs : s ∈ Set.Icc 0 B.energy) {g : Fin n → ℝ}
    (hg : B.Valid s g) (d : Fin n → ℝ) (k : ℝ) :
    loss d (B.schedule s d k) k ≤ loss d g k :=
  by simpa using compare_loss hs hg (le_refl 0) le_rfl d k

private theorem continuous_loss (B : Battery) (d : Fin n → ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) :
    Continuous (fun k ↦ loss d (B.schedule (f k) d k) k) := by
  induction n generalizing f with
  | zero => simp [loss, unserved, continuous_const]
  | succ n ih =>
    simp only [loss_succ, schedule, Fin.cons_zero, Fin.cons_succ]
    have hv : Continuous (fun k ↦ B.dispatch (f k) (d 0 - k)) := by
      unfold dispatch
      fun_prop
    apply Continuous.add
    · exact ((continuous_const.sub continuous_id).sub hv).max continuous_const
    · apply ih
      exact hf.sub (hv.max (continuous_const.mul hv))

theorem valid_idle (hs : s ∈ Set.Icc 0 B.energy) :
    B.Valid s (fun _ : Fin n ↦ 0) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    simp only [Valid, Allowed, after, mul_zero, max_self, sub_zero]
    exact ⟨⟨⟨neg_nonpos.mpr B.charge_nonneg, B.discharge_nonneg⟩, hs⟩, ih⟩

/-- The optimum is attained by dispatch at the limiting load. The resulting
single schedule certifies all smaller increments, while no schedule can do better.
A nonempty trace is needed for a finite bound. -/
theorem exists_optimal_elcc (hs : s ∈ Set.Icc 0 B.energy) (d : Fin (n + 1) → ℝ) (K : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ IsELCC (fun _ ↦ 1) d (B.schedule s d (K - c)) K c ∧
      ∀ x : ℝ, (∃ g, B.Valid s g ∧ loss d g (K - x) ≤ unserved (fun _ ↦ 1) d K) ↔ x ≤ c := by
  let budget := unserved (fun _ ↦ 1) d K
  let L := fun x ↦ loss d (B.schedule s d (K - x)) (K - x)
  let M := budget + B.discharge + K - d 0
  have bound (x : ℝ) (h : L x ≤ budget) : x ≤ M := by
    let g := B.schedule s d (K - x)
    have hg : B.Valid s g := B.schedule_valid hs _ _
    rw [Valid] at hg
    change loss d g (K - x) ≤ budget at h
    rw [loss_succ] at h
    have hn : 0 ≤ loss (fun i : Fin n ↦ d i.succ) (fun i ↦ g i.succ) (K - x) :=
      by
        unfold loss unserved
        exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg zero_le_one (le_max_right _ _)
    unfold M
    linarith only [hn, h, hg.1.1.2, le_max_left (d 0 - (K - x) - g 0) (0 : ℝ)]
  have h0 : L 0 ≤ budget := by
    simpa [L, budget, loss] using optimal hs (valid_idle hs) d K
  have hl : Continuous L :=
    (continuous_loss B d (continuous_const (y := s))).comp (continuous_const.sub continuous_id)
  have hc : IsCompact (Set.Icc 0 M ∩ {x | L x ≤ budget}) :=
    isCompact_Icc.inter_right (isClosed_le hl continuous_const)
  obtain ⟨c, ⟨⟨hc0, _⟩, hgood⟩, hmax⟩ := hc.exists_isMaxOn
    ⟨0, ⟨le_rfl, bound 0 h0⟩, h0⟩ continuous_id.continuousOn
  have upper (x : ℝ) (h : L x ≤ budget) : x ≤ c := by
    rcases le_total x 0 with hx | hx
    · exact hx.trans hc0
    · exact hmax (show x ∈ Set.Icc 0 M ∩ {x | L x ≤ budget} from ⟨⟨hx, bound x h⟩, h⟩)
  let g := B.schedule s d (K - c)
  have hg : B.Valid s g := B.schedule_valid hs _ _
  have hpos : 0 < ∑ _ : Fin (n + 1), (1 : ℝ) :=
    Finset.sum_pos (fun _ _ ↦ zero_lt_one) Finset.univ_nonempty
  obtain ⟨q, _, hq⟩ := exists_elcc (fun _ ↦ zero_le_one) hpos d g K
  have he : IsELCC (fun _ ↦ 1) d g K c := by
    intro x
    exact ⟨fun h ↦ upper x ((optimal hs hg d _).trans h),
      fun hx ↦ (hq x).mpr (hx.trans ((hq c).mp hgood))⟩
  refine ⟨c, hc0, he, fun x ↦ ⟨?_, fun hx ↦ ⟨g, hg, (he x).mpr hx⟩⟩⟩
  rintro ⟨u, hu, h⟩
  exact upper x ((optimal hs hu d _).trans h)

/-- Installed MW cap physical retirements even when additional load headroom
exceeds the entire firm fleet. -/
theorem exists_retirement_limit (hs : s ∈ Set.Icc 0 B.energy) (d : Fin (n + 1) → ℝ)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ r ∈ Set.Icc 0 K, ∀ x : ℝ,
      (x ∈ Set.Icc 0 K ∧ ∃ g, B.Valid s g ∧ loss d g (K - x) ≤ unserved (fun _ ↦ 1) d K) ↔
        x ∈ Set.Icc 0 r := by
  obtain ⟨c, hc, _, h⟩ := exists_optimal_elcc hs d K
  refine ⟨min K c, ⟨le_min hK hc, min_le_left _ _⟩, fun x ↦ ?_⟩
  rw [h x, Set.mem_Icc, Set.mem_Icc, le_min_iff, and_assoc]

/-- An empty 3 MW / 3 MWh battery at 80% efficiency with loads 2 then 10 MW
and 7 firm MW can replace exactly 20/9 MW. Retirement also reduces the energy
available for charging in the first hour. -/
example (x : ℝ) :
    let B : Battery := ⟨3, 3, 3, 4/5, by norm_num, by norm_num, by norm_num,
      by norm_num [Set.mem_Ioc]⟩
    let d : Fin 2 → ℝ := ![2, 10]
    (∃ g, B.Valid 0 g ∧ loss d g (7 - x) ≤ unserved (fun _ ↦ 1) d 7) ↔ x ≤ 20/9 := by
  intro B d
  constructor
  · rintro ⟨g, hg, h⟩
    simp only [Valid] at hg
    have hstock := hg.2.1.2.1
    change 0 ≤ 0 - max (g 0) (4/5 * g 0) - max (g 1) (4/5 * g 1) at hstock
    norm_num [loss, unserved, Fin.sum_univ_two, d] at h
    linarith only [h, hstock, le_max_right (g 0) (4/5 * g 0),
      le_max_left (g 1) (4/5 * g 1), le_max_left (2 - g 0 - (7 - x)) 0,
      le_max_right (2 - g 0 - (7 - x)) 0, le_max_left (10 - g 1 - (7 - x)) 0]
  · intro hx
    refine ⟨![(-25/9 : ℝ), 20/9], ?_, ?_⟩
    · norm_num [Valid, Allowed, after, B, Set.mem_Icc, max_def, Fin.succ]
    · norm_num [loss, unserved, Fin.sum_univ_two, d]
      have ha : (43/9 : ℝ) - (7 - x) ≤ 0 := by linarith
      rw [max_eq_right ha, zero_add]
      exact max_le (by linarith) (by norm_num)

end Battery

end MathEconLibExamples.FirmCapacity
