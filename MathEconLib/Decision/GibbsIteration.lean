/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Decision.RateDistortion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Gibbs updates and the Blahut–Arimoto objective gap

Measure utility in units of a positive price per nat. The prior and comparator
may have zeros. Only the reference action law must have full support.
-/

@[expose] public section
noncomputable section
namespace MathEconLib.Decision.Channel.BA

open Probability
open Real (log exp log_div log_mul log_exp exp_pos log_le_sub_one_of_pos)
variable {S A : Type*} [Fintype S] [Fintype A]

/-- Price-normalized expected utility net of information. -/
def value (π : FinDist S) (u : S → A → ℝ) (K : S → FinDist A) :=
  average π u K - information π K

/-- KL to a reference law. All comparison results require a positive reference. -/
def kl (p q : FinDist A) := ∑ a, p.pmf a * (log (p.pmf a) - log (q.pmf a))

/-- Unconditional action law, reused as the next reference. -/
def output (π : FinDist S) (K : S → FinDist A) := FinDist.finMixture π K

/-- A normalized exponential update, with log partition z. -/
structure Step (u : S → A → ℝ) (q : FinDist A) (K : S → FinDist A) (z : S → ℝ) : Prop where
  start : ∀ a, 0 < q.pmf a
  pos : ∀ s a, 0 < (K s).pmf a
  score : ∀ s a, log ((K s).pmf a) = log (q.pmf a) + u s a - z s

omit [Fintype S] in
/-- Every positive reference admits a Gibbs update. -/
theorem exists_step (u : S → A → ℝ) {q : FinDist A} (hq : ∀ a, 0 < q.pmf a) :
    ∃ K z, Step u q K z := by
  let w := fun s a ↦ q.pmf a * exp (u s a)
  let Z := fun s ↦ ∑ a, w s a
  have hw (s a) : 0 < w s a := mul_pos (hq a) (exp_pos _)
  obtain ⟨a, _⟩ := q.exists_pmf_pos
  have hp (s) : 0 < Z s := Finset.sum_pos (fun i _ ↦ hw s i) ⟨a, Finset.mem_univ _⟩
  let K : S → FinDist A := fun s ↦ ⟨fun i ↦ w s i / Z s,
    fun i ↦ (div_pos (hw s i) (hp s)).le, by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]; exact mul_inv_cancel₀ (hp s).ne'⟩
  refine ⟨K, fun s ↦ log (Z s), hq, fun s i ↦ div_pos (hw s i) (hp s), ?_⟩
  intro s i
  change log (w s i / Z s) = _
  rw [log_div (hw s i).ne' (hp s).ne',
    log_mul (hq i).ne' (exp_pos _).ne', log_exp]

private lemma tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * (log y - log x) ≤ y - x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, zero_mul, sub_zero]; exact hy.le
  have e := log_le_sub_one_of_pos (div_pos hy h)
  rw [log_div hy.ne' h.ne'] at e
  exact (mul_le_mul_of_nonneg_left e hx).trans_eq
    (by rw [mul_sub, mul_div_cancel₀ _ h.ne', mul_one])

theorem kl_nonneg (p : FinDist A) {q : FinDist A} (hq : ∀ a, 0 < q.pmf a) : 0 ≤ kl p q := by
  calc
    0 = ∑ a, (p.pmf a - q.pmf a) := by rw [Finset.sum_sub_distrib, p.sum_one, q.sum_one, sub_self]
    _ ≤ _ := Finset.sum_le_sum fun a _ ↦ by linarith [tangent (p.nonneg a) (hq a)]

variable {u : S → A → ℝ} {q : FinDist A} {K : S → FinDist A} {z : S → ℝ}

omit [Fintype S] in
/-- The exact shortfall in the reference-law problem is KL to the Gibbs row. -/
theorem Step.row_identity (h : Step u q K z) (s : S) (p : FinDist A) :
    p.expect (u s) - kl p q = z s - kl p (K s) := by
  rw [FinDist.expect_eq_sum, kl, kl, ← Finset.sum_sub_distrib]
  conv_rhs => lhs; rw [← one_mul (z s), ← p.sum_one, Finset.sum_mul]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [smul_eq_mul, h.score]; ring

theorem Step.output_pos (h : Step u q K z) (π : FinDist S) (a : A) :
    0 < (output π K).pmf a := by
  obtain ⟨s, hs⟩ := π.exists_pmf_pos
  exact (mul_pos hs (h.pos s a)).trans_le (Finset.single_le_sum
    (fun i _ ↦ mul_nonneg (π.nonneg i) ((K i).nonneg a)) (Finset.mem_univ s))

private lemma center (π : FinDist S) (u : S → A → ℝ) (L : S → FinDist A) (z : S → ℝ) :
    value π u L - π.expect z =
      ∑ a, ∑ s, π.pmf s * ((L s).pmf a *
        (u s a - z s - log ((L s).pmf a) + log (marginal π L a))) := by
  have eq : π.expect z = ∑ a, ∑ s, π.pmf s * ((L s).pmf a * z s) := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, FinDist.sum_one, one_mul,
      FinDist.expect_eq_sum, smul_eq_mul]
  have ea : average π u L = ∑ a, ∑ s, π.pmf s * ((L s).pmf a * u s a) := by
    rw [Finset.sum_comm]; simp only [average, ← Finset.mul_sum]
  rw [value, eq, ea, information, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [show marginal π L a * log (marginal π L a) =
    ∑ s, π.pmf s * (L s).pmf a * log (marginal π L a) from Finset.sum_mul _ _ _]
  simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

/-- Gibbs reoptimization recovers the log partition and a nonnegative marginal gain. -/
theorem Step.gain (h : Step u q K z) (π : FinDist S) :
    value π u K - π.expect z = kl (output π K) q := by
  rw [center]
  apply Finset.sum_congr rfl
  intro a _
  change _ = marginal π K a * (log (marginal π K a) - log (q.pmf a))
  rw [show marginal π K a * (log (marginal π K a) - log (q.pmf a)) =
    ∑ s, π.pmf s * (K s).pmf a * (log (marginal π K a) - log (q.pmf a))
    from Finset.sum_mul _ _ _]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [h.score]; ring

private lemma column (h : Step u q K z) (π : FinDist S) (L : S → FinDist A) (a : A) :
    (∑ s, π.pmf s * ((L s).pmf a *
      (u s a - z s - log ((L s).pmf a) + log (marginal π L a)))) ≤
    marginal π L a * (log (marginal π K a) - log (q.pmf a)) := by
  let b := marginal π L a
  let c := marginal π K a
  have hc : 0 < c := h.output_pos π a
  have hb : 0 ≤ b := (output π L).nonneg a
  let r := log c - log (q.pmf a)
  have eq : marginal π L a * r =
      ∑ s, π.pmf s * ((L s).pmf a * r + ((K s).pmf a * (b/c) - (L s).pmf a)) := by
    simp only [mul_add, mul_sub, ← mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
    change b*r = b*r + (c*(b/c)-b)
    rw [mul_div_cancel₀ _ hc.ne', sub_self, add_zero]
  change _ ≤ marginal π L a * r
  rw [eq]
  apply Finset.sum_le_sum
  intro s _
  rcases (π.nonneg s).eq_or_lt with hs | hs
  · rw [← hs, zero_mul, zero_mul]
  apply mul_le_mul_of_nonneg_left _ hs.le
  rcases ((L s).nonneg a).eq_or_lt with hx | hx
  · rw [← hx, zero_mul, zero_mul, zero_add, sub_zero]
    exact mul_nonneg (h.pos s a).le (div_nonneg hb hc.le)
  have hp : 0 < b := (mul_pos hs hx).trans_le (Finset.single_le_sum
    (fun i _ ↦ mul_nonneg (π.nonneg i) ((L i).nonneg a)) (Finset.mem_univ s))
  have ht := tangent hx.le (mul_pos (h.pos s a) (div_pos hp hc))
  rw [log_mul (h.pos s a).ne' (div_pos hp hc).ne', log_div hp.ne' hc.ne', h.score] at ht
  dsimp [r, b, c] at *
  linarith

/-- Comparator bound after a single marginal update. -/
theorem Step.comparison (h : Step u q K z) (π : FinDist S) (L : S → FinDist A) :
    value π u L - π.expect z ≤ kl (output π L) q - kl (output π L) (output π K) := by
  rw [center, kl, kl, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro a _
  refine (column h π L a).trans_eq ?_
  change _ = marginal π L a * (log (marginal π L a) - log (q.pmf a)) -
    marginal π L a * (log (marginal π L a) - log (marginal π K a))
  ring

/-- A self-consistent positive Gibbs update is globally optimal. -/
theorem Step.optimal (h : Step u q K z) (π : FinDist S) (fixed : output π K = q)
    (L : S → FinDist A) : value π u L ≤ value π u K := by
  have a := h.comparison π L
  rw [fixed, sub_self] at a
  linarith [h.gain π, kl_nonneg (output π K) h.start]

/-- Check log growth of each action share to certify the current payoff
against every alternative, without an optimal policy as input. -/
theorem Step.stop (h : Step u q K z) (π : FinDist S) {ε : ℝ}
    (check : ∀ a, log ((output π K).pmf a) - log (q.pmf a) ≤ ε)
    (L : S → FinDist A) : value π u L - value π u K ≤ ε := by
  have b : kl (output π L) q - kl (output π L) (output π K) ≤ ε := by
    rw [kl, kl, ← Finset.sum_sub_distrib]
    conv_rhs => rw [← one_mul ε, ← (output π L).sum_one, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro a _
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith [check a]) ((output π L).nonneg a)
  linarith [h.comparison π L, h.gain π, kl_nonneg (output π K) h.start]

/-- Index zero is the first Gibbs decision, before the first marginal update. -/
structure Run (π : FinDist S) (u : S → A → ℝ) (Q : ℕ → FinDist A)
    (H : ℕ → S → FinDist A) (Z : ℕ → S → ℝ) : Prop where
  step : ∀ n, Step u (Q n) (H n) (Z n)
  update : ∀ n, Q (n+1) = output π (H n)

/-- A positive starting law can be iterated indefinitely. -/
theorem exists_run (π : FinDist S) (u : S → A → ℝ) (hq : ∀ a, 0 < q.pmf a) :
    ∃ Q H Z, Q 0 = q ∧ Run π u Q H Z := by
  let P := {p : FinDist A // ∀ a, 0 < p.pmf a}
  have ex (p : P) := exists_step u p.property
  choose f g hf using ex
  let next : P → P := fun p ↦ ⟨output π (f p), (hf p).output_pos π⟩
  let R : ℕ → P := Nat.rec ⟨q, hq⟩ (fun _ p ↦ next p)
  exact ⟨fun n ↦ (R n).val, fun n ↦ f (R n), fun n ↦ g (R n), rfl,
    fun n ↦ hf (R n), fun _ ↦ rfl⟩

variable {π : FinDist S} {Q : ℕ → FinDist A} {H : ℕ → S → FinDist A} {Z : ℕ → S → ℝ}

theorem Run.improves (h : Run π u Q H Z) (n : ℕ) :
    value π u (H n) ≤ value π u (H (n+1)) := by
  have a := (h.step (n+1)).comparison π (H n)
  have e : kl (output π (H n)) (Q (n+1)) = 0 := by
    rw [h.update]; simp [kl]
  rw [e] at a
  linarith [(h.step (n+1)).gain π, kl_nonneg (output π (H (n+1))) (h.step (n+1)).start,
    kl_nonneg (output π (H n)) ((h.step (n+1)).output_pos π)]

/-- Last-iterate bound with the residual KL retained. -/
theorem Run.bound (h : Run π u Q H Z) (L : S → FinDist A) (n : ℕ) :
    ((n : ℝ)+1) * (value π u L - value π u (H n)) + kl (output π L) (Q (n+1)) ≤
      kl (output π L) (Q 0) := by
  have one (m : ℕ) : value π u L - value π u (H m) + kl (output π L) (Q (m+1)) ≤
      kl (output π L) (Q m) := by
    rw [h.update]
    linarith [(h.step m).comparison π L, (h.step m).gain π,
      kl_nonneg (output π (H m)) (h.step m).start]
  induction n with
  | zero => simpa using one 0
  | succ n ih =>
    rw [Nat.cast_succ]
    have hn : 0 ≤ (n : ℝ)+1 := by positivity
    linarith [one (n+1), mul_le_mul_of_nonneg_left (h.improves n) hn]

open Filter Topology

/-- Objective convergence to an attained maximum. This makes no claim of
convergence to a particular maximizing channel when there are ties. -/
theorem Run.converges (h : Run π u Q H Z) :
    ∃ L, (∀ M, value π u M ≤ value π u L) ∧
      Tendsto (fun n ↦ value π u (H n)) atTop (𝓝 (value π u L)) := by
  have hc : Continuous (value π u) := (continuous_average π u).sub (continuous_information π)
  obtain ⟨L, _, hm⟩ := isCompact_univ.exists_isMaxOn ⟨H 0, Set.mem_univ _⟩ hc.continuousOn
  have opt (M) : value π u M ≤ value π u L := hm (Set.mem_univ M)
  refine ⟨L, opt, ?_⟩
  have ht : Tendsto (fun n : ℕ ↦ kl (output π L) (Q 0) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lo := (tendsto_const_nhds (x := value π u L)).sub ht
  rw [sub_zero] at lo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ opt (H n))
  apply eventually_atTop.mpr
  refine ⟨1, fun n hn ↦ ?_⟩
  change value π u L - _ ≤ _
  rw [sub_le_comm, le_div_iff₀ (show 0 < (n : ℝ) by exact_mod_cast hn)]
  linarith [h.bound L n, opt (H n), kl_nonneg (output π L) (h.step (n+1)).start]

/-- Starting uniformly gives an explicit bound with no unknown optimizer
in the error term. The initial decision counts as one step. -/
theorem Run.uniform_bound (h : Run π u Q H Z)
    (init : ∀ a, (Q 0).pmf a = 1 / (Fintype.card A : ℝ)) (n : ℕ) (L : S → FinDist A) :
    value π u L - value π u (H n) ≤ log (Fintype.card A) / ((n : ℝ)+1) := by
  have ub (p : FinDist A) : kl p (Q 0) ≤ log (Fintype.card A) := by
    conv_rhs => rw [← one_mul (log _), ← p.sum_one, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro a _
    rw [init, one_div, Real.log_inv]
    rcases (p.nonneg a).eq_or_lt with he | hp
    · rw [← he, zero_mul, zero_mul]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.log_nonpos hp.le (p.pmf_le_one a)]) hp.le
  rw [le_div_iff₀ (by positivity)]
  linarith [h.bound L n, ub (output π L), kl_nonneg (output π L) (h.step (n+1)).start]

/-- Convert a fixed-price stopping certificate into a hard-budget payoff bound
for a feasible candidate. The unused nats must be added to the error. -/
theorem Step.budget_stop (h : Step u q K z) (π : FinDist S) {ε C : ℝ}
    (check : ∀ a, log ((output π K).pmf a) - log (q.pmf a) ≤ ε)
    (feas : information π K ≤ C) (L : S → FinDist A) (hl : information π L ≤ C) :
    0 ≤ C - information π K ∧
    average π u L - average π u K ≤ ε + (C - information π K) := by
  have b := h.stop π check L
  unfold value at b
  exact ⟨sub_nonneg.mpr feas, by linarith⟩

end MathEconLib.Decision.Channel.BA
