/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Competition.ResearchEntry
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Productive replication and discovery prizes

Each lab costs f and fails independently with probability q. A discovery creates
social value H once. A prize V is paid only on discovery. By symmetry each of n
risk-neutral entrants receives one nth of the expected award ex ante. The award
is a transfer. There is no extra cost of public funds.

See Wright (1983), *The Economics of Invention Incentives*, and Langinier and
Moschini (2002), *The Economics of Patents: An Overview*. We use integer entry
counts, finite capacity and pure equilibrium throughout.
-/

@[expose] public section

namespace MathEconLibExamples.UncertainDiscovery

open MathEconLib.GameTheory ResearchEntry

/-- Complement of independent joint failure. -/
noncomputable def success (q : ℝ) (n : ℕ) := 1 - q ^ n

/-- Expected net social value with n labs. -/
noncomputable def welfare (q H f : ℝ) (n : ℕ) := H * success q n - n * f

/-- Expected gross contribution of the next lab. -/
noncomputable def marginal (q H : ℝ) (n : ℕ) := H * (1 - q) * q ^ n

variable {q H f V : ℝ} {n m N : ℕ}

theorem increment (q H f : ℝ) (n : ℕ) :
    welfare q H f (n+1) - welfare q H f n = marginal q H n - f := by
  unfold welfare success marginal
  rw [pow_succ, Nat.cast_succ]
  ring

/-- Under independent repeated attempts, n labs over t periods have the same
chance of discovery as n*t attempts. Replication improves every positive deadline. -/
theorem deadline (hq : 0 < q) (hu : q < 1) {t : ℕ} (ht : 0 < t) (n : ℕ) :
    success (q ^ t) n = success q (n * t) ∧
      success (q ^ t) n < success (q ^ t) (n+1) := by
  have he := pow_lt_one₀ hq.le hu ht.ne'
  unfold success
  rw [Nat.mul_comm n t, pow_mul, pow_succ]
  exact ⟨rfl, sub_lt_sub_left (mul_lt_of_lt_one_right (by positivity) he) _⟩

/-- Summing independent Bernoulli weights over every outcome except all-failure
gives the discovery probability, also for the empty population. -/
theorem independent (q : ℝ) (n : ℕ) :
    (∑ x ∈ (Finset.univ : Finset (Fin n → Bool)).erase (fun _ ↦ false),
      ∏ i, if x i then 1 - q else q) = success q n := by
  let w (i : Fin n) (b : Bool) := if b then 1 - q else q
  have hw : (∑ x : Fin n → Bool, ∏ i, w i (x i)) = 1 := by
    rw [← Fintype.prod_sum (κ := fun _ ↦ Bool) w]
    simp [w]
  have he := Finset.sum_erase_add Finset.univ (fun x : Fin n → Bool ↦ ∏ i, w i (x i))
    (Finset.mem_univ (fun _ ↦ false))
  rw [hw] at he
  simpa [w, success] using eq_sub_of_add_eq he

/-- Tail-sum expected waiting time censored after T periods. Each additional lab
strictly shortens this expectation as soon as a second period is available. -/
theorem faster (hq : 0 < q) (hu : q < 1) {T : ℕ} (ht : 1 < T) (n : ℕ) :
    (∑ t ∈ Finset.range T, (1 - success (q ^ t) (n+1))) <
      ∑ t ∈ Finset.range T, (1 - success (q ^ t) n) := by
  apply Finset.sum_lt_sum
  · intro t _
    by_cases he : t = 0
    · simp [he, success]
    exact (sub_lt_sub_left (deadline hq hu (Nat.pos_of_ne_zero he) n).2 _).le
  · exact ⟨1, Finset.mem_range.mpr ht, sub_lt_sub_left (deadline hq hu Nat.one_pos n).2 _⟩


/-- Local tests characterize all global optima, including ties at either boundary. -/
theorem optimal_iff (hq : 0 ≤ q) (hu : q ≤ 1) (hH : 0 ≤ H) (hn : n ≤ N) (f : ℝ) :
    (∀ m ≤ N, welfare q H f m ≤ welfare q H f n) ↔
      (0 < n → f ≤ marginal q H (n-1)) ∧ (n < N → marginal q H n ≤ f) := by
  have dec : Antitone (marginal q H) := fun i j hij ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq hu hij)
      (mul_nonneg hH (sub_nonneg.mpr hu))
  constructor
  · intro h
    constructor
    · intro hp
      have he := increment q H f (n-1)
      rw [Nat.sub_add_cancel hp] at he
      linarith [h (n-1) (by omega)]
    · intro hp
      linarith [h (n+1) hp, increment q H f n]
  · rintro ⟨left, right⟩ m hm
    rcases le_total m n with h | h
    · suffices ∀ j, m ≤ j → j ≤ n → welfare q H f m ≤ welfare q H f j from this _ h le_rfl
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ ↦ le_rfl
      | succ i _ ih =>
        intro hi
        linarith [ih (by omega), increment q H f i, left (by omega),
          dec (show i ≤ n-1 by omega)]
    · induction m, h using Nat.le_induction with
      | base => exact le_rfl
      | succ i hi ih =>
        linarith [ih (by omega), increment q H f i, right (by omega), dec hi]

/-- Cost divided by the ex ante share of one unit of prize. At zero entrants
the lower threshold is zero by convention. -/
noncomputable def threshold (q f : ℝ) (n : ℕ) := n * f / success q n

private theorem pos (hq : 0 ≤ q) (hu : q < 1) (hn : 0 < n) : 0 < success q n :=
  sub_pos.mpr (pow_lt_one₀ hq hu hn.ne')

/-- At positive participation the average discovery contribution exceeds the
next marginal contribution. -/
theorem wedge (hq : 0 < q) (hu : q < 1) (hn : 0 < n) :
    n * ((1 - q) * q ^ n) < success q n := by
  induction n, hn using Nat.le_induction with
  | base =>
    simpa [success] using mul_lt_of_lt_one_right (sub_pos.mpr hu) hu
  | succ i _ ih =>
    have he := mul_lt_of_lt_one_right (show 0 < (1-q) * q ^ i by
      exact mul_pos (sub_pos.mpr hu) (by positivity)) hu
    have hh := mul_le_mul_of_nonneg_left he.le (Nat.cast_nonneg (α := ℝ) i)
    unfold success at *
    rw [Nat.cast_succ, pow_succ]
    linarith

theorem increasing (hq : 0 < q) (hu : q < 1) (hf : 0 < f) :
    StrictMono (threshold q f) := by
  apply strictMono_nat_of_lt_succ
  intro i
  by_cases hi : i = 0
  · subst i
    simpa [threshold, success] using div_pos hf (sub_pos.mpr hu)
  apply (div_lt_div_iff₀ (pos hq.le hu (Nat.pos_of_ne_zero hi))
    (pos hq.le hu (Nat.succ_pos i))).mpr
  have he := mul_lt_mul_of_pos_right (wedge hq hu (Nat.pos_of_ne_zero hi)) hf
  unfold success at *
  rw [pow_succ, Nat.cast_succ]
  linarith

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Symmetric expected prize conditional on the number entering. -/
noncomputable def contest (I : Type*) [Fintype I] (q V f : ℝ) :
    StrategicGame I (fun _ ↦ Bool) ℝ where
  payoff i u := if u i then V * success q (labs u).card / (labs u).card - f else 0

/-- Exact closed interval of prizes supporting a given profile. At capacity
there is no outsider to set an upper bound. -/
theorem prize_iff (hq : 0 ≤ q) (hu : q < 1) (hV : 0 ≤ V) (f : ℝ) (u : I → Bool) :
    (contest I q V f).IsNash u ↔ threshold q f (labs u).card ≤ V ∧
      ((labs u).card < Fintype.card I → V ≤ threshold q f ((labs u).card + 1)) := by
  have join (i : I) (h : u i = false) :
      (labs (Function.update u i true)).card = (labs u).card + 1 := by
    have he : labs (Function.update u i true) = insert i (labs u) := by
      ext j
      by_cases hj : j = i <;> simp [labs, hj]
    rw [he, Finset.card_insert_of_notMem (by simp [labs, h])]
  have exit (hn : 0 < (labs u).card) :
      0 ≤ V * success q (labs u).card / (labs u).card - f ↔
        threshold q f (labs u).card ≤ V := by
    rw [sub_nonneg, le_div_iff₀' (by exact_mod_cast hn : (0:ℝ) < (labs u).card),
      threshold, div_le_iff₀ (pos hq hu hn)]
  have enter :
      V * success q ((labs u).card + 1) / (↑((labs u).card + 1 : ℕ) : ℝ) - f ≤ 0 ↔
        V ≤ threshold q f ((labs u).card + 1) := by
    rw [sub_nonpos, div_le_iff₀' (by positivity), threshold,
      le_div_iff₀ (pos hq hu (Nat.succ_pos _))]
  rw [StrategicGame.isNash_iff]
  constructor
  · intro h
    constructor
    · by_cases hn : (labs u).card = 0
      · simpa [threshold, hn] using hV
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
      have he : u i = true := by simpa [labs] using hi
      exact (exit (Nat.pos_of_ne_zero hn)).mp (by simpa [contest, he] using h i false)
    · intro hn
      rw [← Finset.card_univ] at hn
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hn
      have he : u i = false := by simpa [labs] using hi
      exact enter.mp (by simpa [contest, he, join i he] using h i true)
  · rintro ⟨lo, high⟩ i z
    by_cases he : z = u i
    · rw [he, Function.update_eq_self]
    cases hi : u i with
    | false =>
      have hz : z = true := by cases z <;> simp_all
      have hn : (labs u).card < Fintype.card I := by
        apply ((labs u).card_lt_iff_ne_univ).mpr
        exact fun h ↦ (show i ∉ labs u by simp [labs, hi]) (h.symm ▸ Finset.mem_univ i)
      simpa [contest, hz, hi, join i hi] using enter.mpr (high hn)
    | true =>
      have hz : z = false := by cases z <;> simp_all
      have hn := Finset.card_pos.mpr (show (labs u).Nonempty from ⟨i, by simp [labs, hi]⟩)
      simpa [contest, hz, hi] using (exit hn).mpr lo

/-- Free entry has a pure equilibrium, including at prize ties. -/
theorem exists_equilibrium (I : Type*) [Fintype I] [DecidableEq I]
    (hq : 0 ≤ q) (hu : q < 1) (hV : 0 ≤ V) (f : ℝ) :
    ∃ u, (contest I q V f).IsNash u := by
  classical
  let S := (Finset.range (Fintype.card I + 1)).filter fun n ↦ threshold q f n ≤ V
  have hs : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨by simp, by simpa [threshold] using hV⟩⟩
  let j := S.max' hs
  obtain ⟨hj, he⟩ := Finset.mem_filter.mp (show j ∈ S from Finset.max'_mem _ _)
  obtain ⟨u, hu'⟩ := realize (I := I) (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  refine ⟨u, ?_⟩
  rw [prize_iff hq hu hV, hu']
  refine ⟨he, fun ht ↦ ?_⟩
  by_contra! hl
  have hh : j + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hl.le⟩
  exact (Nat.not_succ_le_self j) (Finset.le_max' S _ hh)

/-- To pin down a count in every pure equilibrium the two thresholds must
be strict whenever the corresponding neighboring count exists. -/
theorem implements_iff (hq : 0 < q) (hu : q < 1) (hf : 0 < f) (hV : 0 ≤ V)
    (hn : n ≤ Fintype.card I) :
    (∀ u : I → Bool, (contest I q V f).IsNash u ↔ (labs u).card = n) ↔
      (0 < n → threshold q f n < V) ∧
      (n < Fintype.card I → V < threshold q f (n+1)) := by
  have inc := increasing hq hu hf
  have eq := prize_iff hq.le hu hV f (I := I)
  constructor
  · intro all
    obtain ⟨u, he⟩ := realize hn
    have hw := (eq u).mp ((all u).mpr he)
    rw [he] at hw
    constructor
    · intro hp
      by_contra! hlo
      obtain ⟨v, hv⟩ := realize (I := I) (show n-1 ≤ Fintype.card I by omega)
      have hh : (contest I q V f).IsNash v := by
        rw [eq, hv, Nat.sub_add_cancel hp]
        exact ⟨(inc.monotone (Nat.sub_le _ _)).trans hw.1, fun _ ↦ hlo⟩
      have := (all v).mp hh
      omega
    · intro hp
      by_contra! hhi
      obtain ⟨v, hv⟩ := realize (I := I) hp
      have hh : (contest I q V f).IsNash v := by
        rw [eq, hv]
        exact ⟨hhi, fun _ ↦ (hw.2 hp).trans (inc.monotone (Nat.le_succ _))⟩
      have := (all v).mp hh
      omega
  · rintro ⟨lo, hi⟩ u
    rw [eq]
    constructor
    · rintro ⟨exit, enter⟩
      have bound := Finset.card_le_univ (labs u)
      rcases lt_trichotomy (labs u).card n with h | h | h
      · exact ((lo (by omega)).not_ge ((enter (by omega)).trans (inc.monotone h))).elim
      · exact h
      · exact ((hi (by omega)).not_ge ((inc.monotone h).trans exit)).elim
    · intro he
      rw [he]
      refine ⟨?_, fun h ↦ (hi h).le⟩
      by_cases h : n = 0
      · simpa [h, threshold] using hV
      exact (lo (Nat.pos_of_ne_zero h)).le

/-- Pick an optimal integer count and a nonnegative prize implementing exactly
that count. The midpoint also works for zero entry and at capacity. -/
theorem design (I : Type*) [Fintype I] [DecidableEq I] (hq : 0 < q) (hu : q < 1)
    (hf : 0 < f) (H : ℝ) :
    ∃ n ≤ Fintype.card I, (∀ m ≤ Fintype.card I, welfare q H f m ≤ welfare q H f n) ∧
      ∃ V : ℝ, V = (threshold q f n + threshold q f (n+1)) / 2 ∧ 0 ≤ V ∧
        (∃ u, (contest I q V f).IsNash u) ∧
        ∀ u, (contest I q V f).IsNash u ↔ (labs u).card = n := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range (Fintype.card I + 1))
    (welfare q H f) ⟨0, by simp⟩
  have hcap := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have inc := increasing hq hu hf
  have ht := inc (Nat.lt_succ_self j)
  have hz : 0 ≤ threshold q f j := by
    simpa [show threshold q f 0 = 0 by simp [threshold]] using inc.monotone (Nat.zero_le j)
  let v := (threshold q f j + threshold q f (j+1)) / 2
  have hv : 0 ≤ v := by unfold v; linarith
  refine ⟨j, hcap, fun m hm ↦ hmax m (Finset.mem_range.mpr (by omega)), v, rfl, hv,
    exists_equilibrium I hq.le hu hv f, (implements_iff hq hu hf hv hcap).mpr ?_⟩
  unfold v
  constructor <;> intro _ <;> linarith

omit [DecidableEq I] in
/-- At any equilibrium the two strict tests detect excess and insufficient
entry respectively. Equality at a marginal threshold is efficient. -/
theorem failure_iff (hq : 0 ≤ q) (hu : q ≤ 1) (hH : 0 ≤ H) (f : ℝ) (u : I → Bool) :
    let j := (labs u).card
    (∃ m ≤ Fintype.card I, welfare q H f j < welfare q H f m) ↔
      (0 < j ∧ marginal q H (j-1) < f) ∨
      (j < Fintype.card I ∧ f < marginal q H j) := by
  have he := not_congr (optimal_iff hq hu hH (Finset.card_le_univ (labs u)) f)
  push Not at he
  simp only [imp_iff_not_or, not_or, not_not, not_le] at he
  exact he

/-- The next entrant's chance of sharing in discovery exceeds or equals its
chance of being pivotal. The gap is strict if there are already active labs. -/
theorem average_bound (hq : 0 < q) (hu : q < 1) (n : ℕ) :
    ((n : ℝ) + 1) * ((1 - q) * q ^ n) ≤ success q (n+1) := by
  by_cases hn : n = 0
  · simp [hn, success]
  have he := wedge hq hu (Nat.pos_of_ne_zero hn)
  unfold success at *
  rw [pow_succ]
  linarith

/-- If the discovery prize equals social value, free entry cannot leave a
strictly beneficial extra lab unfunded. Only excessive entry can be inefficient. -/
theorem full_value (hq : 0 < q) (hu : q < 1) (hH : 0 ≤ H) {u : I → Bool}
    (h : (contest I q H f).IsNash u) :
    let j := (labs u).card
    (∃ m ≤ Fintype.card I, welfare q H f j < welfare q H f m) ↔
      0 < j ∧ marginal q H (j-1) < f := by
  have hn := ((prize_iff hq.le hu hH f u).mp h).2
  dsimp only
  refine (failure_iff hq.le hu.le hH f u).trans ?_
  refine or_iff_left ?_
  rintro ⟨hc, hl⟩
  have he := (le_div_iff₀ (pos hq.le hu (Nat.succ_pos _))).mp (hn hc)
  rw [Nat.cast_succ] at he
  have ha := mul_le_mul_of_nonneg_left (average_bound hq hu (labs u).card) hH
  have ht := mul_lt_mul_of_pos_left hl (by positivity : (0:ℝ) < (labs u).card + 1)
  unfold marginal at ht
  linarith only [he, ha, ht]

end MathEconLibExamples.UncertainDiscovery
