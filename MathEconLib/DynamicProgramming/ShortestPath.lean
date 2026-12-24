/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Undiscounted stochastic shortest-path certificates

The discounted theory in `StochasticBellman` buys uniqueness and residual
bounds from the factor `β < 1`. Many finite-state problems are undiscounted
(`β = 1`) yet can be well posed when a suitable exit certificate is available: job
search with a positive exit probability, loan workout, inventory depletion.
There a *drift certificate* replaces the discount factor: a potential `V`,
strictly positive off a set of absorbing exit states and zero on them, and a
positive per-state cost `c`, such that along every feasible action

`(row s a).expect V ≤ V s - c s`.

The expected potential drops by at least the local cost at every step.
The ratio `V s / c s` translates a state-specific residual scale into an error bound;
it is not in general an expected exit time when `c` varies by state.

## Main results

* `DriftCertificate.eq_of_solves`: the undiscounted Bellman equation has at
  most one solution pinned to zero on the exit set.
* `DriftCertificate.abs_sub_le`: if a trial table `v` has relative residual
  `|bellman M 1 v s - v s| ≤ ε * c s` off the exit set, then every solution
  `u` satisfies `|u s - v s| ≤ ε * V s`, i.e. the residual scale `ε * c s`
  times the statewise factor `V s / c s` (see `DriftCertificate.abs_sub_le_div`).
* The separate shortest-path example exhibits a job-search solution attaining the
  residual bound, and a self-loop showing why a drift certificate is needed.

The proofs use the `V`-weighted sup-norm contraction in attainment form: at a
state maximizing `(u - z) / V`, the drift makes the Bellman difference
strictly smaller than the weighted maximum unless that maximum is
nonpositive. No Banach fixed-point argument is used, and existence of a
solution is not asserted in general; the separate job-search example exhibits its
solution in closed form.

## References

* Dimitri P. Bertsekas and John N. Tsitsiklis (1991), *An Analysis of
  Stochastic Shortest Path Problems*, Mathematics of Operations Research
  16(3), 580–595. <https://doi.org/10.1287/moor.16.3.580>.
* Martin L. Puterman (1994), *Markov Decision Processes: Discrete Stochastic
  Dynamic Programming*, Chapter 7 (stochastic shortest path).
  <https://doi.org/10.1002/9780470316887>.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability NNReal

namespace MathEconLib.DynamicProgramming.StochasticBellman

variable {S A : Type*} [Fintype S] [DecidableEq S] (M : Model S A)

omit [DecidableEq S] in
/-- Expectation of an affine combination, in the lambda form used below. -/
private theorem expect_add_mul (d : FinDist S) (f g : S → ℝ) (c : ℝ) :
    d.expect (fun t => f t + c * g t) = d.expect f + c * d.expect g := by
  have h : (fun t => f t + c * g t) = f + c • g := by
    funext t
    simp [smul_eq_mul]
  rw [h, FinDist.expect_add, FinDist.expect_smul, smul_eq_mul]

omit [DecidableEq S] in
/-- Expectation of an affine difference, in the lambda form used below. -/
private theorem expect_sub_mul (d : FinDist S) (f g : S → ℝ) (c : ℝ) :
    d.expect (fun t => f t - c * g t) = d.expect f - c * d.expect g := by
  have h : (fun t => c * g t) = c • g := by
    funext t
    simp [smul_eq_mul]
  rw [FinDist.expect_sub, h, FinDist.expect_smul, smul_eq_mul]

omit [DecidableEq S] in
/-- Expectation of a constant multiple, in the lambda form used below. -/
private theorem expect_const_mul (d : FinDist S) (c : ℝ) (f : S → ℝ) :
    d.expect (fun t => c * f t) = c * d.expect f := by
  have h : (fun t => c * f t) = c • f := by
    funext t
    simp [smul_eq_mul]
  rw [h, FinDist.expect_smul, smul_eq_mul]

/-- A drift certificate for the undiscounted Bellman operator of `M`.

The `exit` states are absorbing and pay no reward; a solution of the
undiscounted Bellman equation is only considered with value pinned to zero
there. Off the exit set the `potential` and the `cost` are strictly positive
and every feasible action drops the expected potential by at least the
local cost. -/
structure DriftCertificate (M : Model S A) where
  /-- Absorbing exit states; values are pinned to zero there. -/
  exit : Finset S
  /-- Drift potential: zero on exit states, strictly positive elsewhere. -/
  potential : S → ℝ
  /-- Per-state drift decrement: strictly positive off the exit set. -/
  cost : S → ℝ
  /-- Exit states are absorbing under every feasible action. -/
  exit_absorbing : ∀ s ∈ exit, ∀ a ∈ M.menu s, M.row s a = FinDist.pure s
  /-- Exit states pay no reward under every feasible action. -/
  exit_reward : ∀ s ∈ exit, ∀ a ∈ M.menu s, M.reward s a = 0
  /-- The potential vanishes on exit states. -/
  potential_exit : ∀ s ∈ exit, potential s = 0
  /-- The potential is strictly positive off the exit set. -/
  potential_pos : ∀ s ∉ exit, 0 < potential s
  /-- The cost is strictly positive off the exit set. -/
  cost_pos : ∀ s ∉ exit, 0 < cost s
  /-- Expected drift: along every feasible action at a non-exit state, the
  expected potential drops by at least the local cost. -/
  drift : ∀ s ∉ exit, ∀ a ∈ M.menu s,
    (M.row s a).expect potential ≤ potential s - cost s

namespace DriftCertificate

variable (C : DriftCertificate M)

/-- At an exit state the undiscounted Bellman operator is the identity:
the state is absorbing and pays nothing. -/
theorem bellman_apply_of_mem_exit {v : S → ℝ} {s : S} (hs : s ∈ C.exit) :
    bellman M 1 v s = v s := by
  obtain ⟨a, ha, he⟩ := attained M 1 v s
  rw [he]
  simp [score, C.exit_absorbing s hs a ha, C.exit_reward s hs a ha,
    FinDist.expect_pure]

/-- Shifting a trial table up by `ε` times the potential gives a
supersolution, provided the table's residual is at most `ε * cost`. -/
theorem bellman_shift_le {v : S → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hres : ∀ s ∉ C.exit, bellman M 1 v s - v s ≤ ε * C.cost s) (s : S) :
    bellman M 1 (fun t => v t + ε * C.potential t) s ≤ v s + ε * C.potential s := by
  by_cases hs : s ∈ C.exit
  · exact (C.bellman_apply_of_mem_exit (M := M)
      (v := fun t => v t + ε * C.potential t) hs).le
  · obtain ⟨a, ha, he⟩ := attained M 1 (fun t => v t + ε * C.potential t) s
    rw [he]
    have hexp : (M.row s a).expect (fun t => v t + ε * C.potential t)
        = (M.row s a).expect v + ε * (M.row s a).expect C.potential :=
      expect_add_mul _ _ _ _
    have hscore : score M 1 (fun t => v t + ε * C.potential t) s a
        ≤ v s + ε * C.potential s := by
      have hdrift := mul_le_mul_of_nonneg_left (C.drift s hs a ha) hε
      have hle := score_le_bellman M 1 v s ha
      have hres' := hres s hs
      simp only [score, NNReal.coe_one, one_mul] at hle
      simp only [score, NNReal.coe_one, one_mul, hexp]
      linarith only [hdrift, hle, hres']
    exact hscore

/-- Shifting a trial table down by `ε` times the potential gives a
subsolution, provided the table's residual is at least `-ε * cost`. -/
theorem le_bellman_shift {v : S → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hres : ∀ s ∉ C.exit, -(ε * C.cost s) ≤ bellman M 1 v s - v s) (s : S) :
    v s - ε * C.potential s ≤ bellman M 1 (fun t => v t - ε * C.potential t) s := by
  by_cases hs : s ∈ C.exit
  · exact (C.bellman_apply_of_mem_exit (M := M)
      (v := fun t => v t - ε * C.potential t) hs).ge
  · obtain ⟨a, ha, he⟩ := attained M 1 v s
    have hexp : (M.row s a).expect (fun t => v t - ε * C.potential t)
        = (M.row s a).expect v - ε * (M.row s a).expect C.potential :=
      expect_sub_mul _ _ _ _
    have hscore : v s - ε * C.potential s
        ≤ score M 1 (fun t => v t - ε * C.potential t) s a := by
      have hdrift := mul_le_mul_of_nonneg_left (C.drift s hs a ha) hε
      have hres' := hres s hs
      simp only [score, NNReal.coe_one, one_mul] at he
      simp only [score, NNReal.coe_one, one_mul, hexp]
      linarith only [hdrift, hres', he]
    exact hscore.trans (score_le_bellman M 1 _ s ha)

/-- Weighted comparison, upper side: a solution lies below every pinned
supersolution. At a state maximizing `(u - z) / potential`, the drift makes
the Bellman difference strictly smaller than the weighted maximum unless
that maximum is nonpositive. On exit states the ratio is `0 / 0 = 0`
automatically, since both tables and the potential vanish there. -/
theorem le_of_bellman_le {u z : S → ℝ}
    (hu : bellman M 1 u = u) (hu0 : ∀ s ∈ C.exit, u s = 0)
    (hz0 : ∀ s ∈ C.exit, z s = 0) (hz : ∀ s, bellman M 1 z s ≤ z s) (s : S) :
    u s ≤ z s := by
  classical
  rcases isEmpty_or_nonempty S with hE | hNE
  · exact (hE.false s).elim
  · haveI := hNE
    obtain ⟨s₀, -, hs₀⟩ := Finset.exists_max_image Finset.univ
      (fun t => (u t - z t) / C.potential t) Finset.univ_nonempty
    -- `R` is the maximum weighted ratio `(u - z) / potential`.
    set R : ℝ := (u s₀ - z s₀) / C.potential s₀ with hR
    have hw_le : ∀ t, (u t - z t) / C.potential t ≤ R :=
      fun t => hs₀ t (Finset.mem_univ t)
    have hd_le : ∀ t, u t - z t ≤ R * C.potential t := by
      intro t
      by_cases ht : t ∈ C.exit
      · rw [hu0 t ht, hz0 t ht, C.potential_exit t ht]
        simp
      · exact (div_le_iff₀ (C.potential_pos t ht)).mp (hw_le t)
    suffices hR0 : R ≤ 0 by
      by_cases hs' : s ∈ C.exit
      · rw [hu0 s hs', hz0 s hs']
      · have h := hd_le s
        have hVp : 0 ≤ C.potential s := (C.potential_pos s hs').le
        have hle : u s - z s ≤ 0 := h.trans (mul_nonpos_of_nonpos_of_nonneg hR0 hVp)
        linarith only [hle]
    by_contra hRpos
    push Not at hRpos
    -- The maximizing state is not an exit state: the ratio is `0` there.
    have hs₀exit : s₀ ∉ C.exit := by
      intro hmem
      have h0 : R = 0 := by
        rw [hR, hu0 s₀ hmem, hz0 s₀ hmem, C.potential_exit s₀ hmem]
        simp
      linarith only [h0, hRpos]
    have hV0 : 0 < C.potential s₀ := C.potential_pos s₀ hs₀exit
    have hds₀ : u s₀ - z s₀ = R * C.potential s₀ := by
      rw [hR]
      exact (div_mul_cancel₀ _ hV0.ne').symm
    obtain ⟨a, ha, he⟩ := attained M 1 u s₀
    have hstep1 : u s₀ - z s₀ ≤ (M.row s₀ a).expect (fun t => u t - z t) := by
      have h1 : u s₀ - z s₀ ≤ bellman M 1 u s₀ - bellman M 1 z s₀ := by
        have hui : bellman M 1 u s₀ = u s₀ := congrFun hu s₀
        linarith only [hui, hz s₀]
      have h2 : bellman M 1 u s₀ - bellman M 1 z s₀
          ≤ (M.row s₀ a).expect (fun t => u t - z t) := by
        have hle := score_le_bellman M 1 z s₀ ha
        rw [he]
        simp only [score, NNReal.coe_one, one_mul] at hle ⊢
        rw [FinDist.expect_sub]
        linarith only [hle]
      exact h1.trans h2
    have hstep2 : (M.row s₀ a).expect (fun t => u t - z t)
        ≤ R * (C.potential s₀ - C.cost s₀) :=
      ((M.row s₀ a).expect_mono _ _ hd_le).trans (by
        rw [expect_const_mul]
        exact mul_le_mul_of_nonneg_left (C.drift s₀ hs₀exit a ha) hRpos.le)
    have hcost : 0 < R * C.cost s₀ := mul_pos hRpos (C.cost_pos s₀ hs₀exit)
    linarith only [hds₀, hstep1, hstep2, hcost]

/-- Weighted comparison, lower side: a pinned subsolution lies below every
solution. Mirror of `le_of_bellman_le`. -/
theorem le_of_le_bellman {u z : S → ℝ}
    (hu : bellman M 1 u = u) (hu0 : ∀ s ∈ C.exit, u s = 0)
    (hz0 : ∀ s ∈ C.exit, z s = 0) (hz : ∀ s, z s ≤ bellman M 1 z s) (s : S) :
    z s ≤ u s := by
  classical
  rcases isEmpty_or_nonempty S with hE | hNE
  · exact (hE.false s).elim
  · haveI := hNE
    obtain ⟨s₀, -, hs₀⟩ := Finset.exists_max_image Finset.univ
      (fun t => (z t - u t) / C.potential t) Finset.univ_nonempty
    set R : ℝ := (z s₀ - u s₀) / C.potential s₀ with hR
    have hw_le : ∀ t, (z t - u t) / C.potential t ≤ R :=
      fun t => hs₀ t (Finset.mem_univ t)
    have hd_le : ∀ t, z t - u t ≤ R * C.potential t := by
      intro t
      by_cases ht : t ∈ C.exit
      · rw [hu0 t ht, hz0 t ht, C.potential_exit t ht]
        simp
      · exact (div_le_iff₀ (C.potential_pos t ht)).mp (hw_le t)
    suffices hR0 : R ≤ 0 by
      by_cases hs' : s ∈ C.exit
      · rw [hu0 s hs', hz0 s hs']
      · have h := hd_le s
        have hVp : 0 ≤ C.potential s := (C.potential_pos s hs').le
        have hle : z s - u s ≤ 0 := h.trans (mul_nonpos_of_nonpos_of_nonneg hR0 hVp)
        linarith only [hle]
    by_contra hRpos
    push Not at hRpos
    have hs₀exit : s₀ ∉ C.exit := by
      intro hmem
      have h0 : R = 0 := by
        rw [hR, hu0 s₀ hmem, hz0 s₀ hmem, C.potential_exit s₀ hmem]
        simp
      linarith only [h0, hRpos]
    have hV0 : 0 < C.potential s₀ := C.potential_pos s₀ hs₀exit
    have hds₀ : z s₀ - u s₀ = R * C.potential s₀ := by
      rw [hR]
      exact (div_mul_cancel₀ _ hV0.ne').symm
    obtain ⟨a, ha, he⟩ := attained M 1 z s₀
    have hstep1 : z s₀ - u s₀ ≤ (M.row s₀ a).expect (fun t => z t - u t) := by
      have h1 : z s₀ - u s₀ ≤ bellman M 1 z s₀ - bellman M 1 u s₀ := by
        have hui : bellman M 1 u s₀ = u s₀ := congrFun hu s₀
        linarith only [hui, hz s₀]
      have h2 : bellman M 1 z s₀ - bellman M 1 u s₀
          ≤ (M.row s₀ a).expect (fun t => z t - u t) := by
        have hle := score_le_bellman M 1 u s₀ ha
        rw [he]
        simp only [score, NNReal.coe_one, one_mul] at hle ⊢
        rw [FinDist.expect_sub]
        linarith only [hle]
      exact h1.trans h2
    have hstep2 : (M.row s₀ a).expect (fun t => z t - u t)
        ≤ R * (C.potential s₀ - C.cost s₀) :=
      ((M.row s₀ a).expect_mono _ _ hd_le).trans (by
        rw [expect_const_mul]
        exact mul_le_mul_of_nonneg_left (C.drift s₀ hs₀exit a ha) hRpos.le)
    have hcost : 0 < R * C.cost s₀ := mul_pos hRpos (C.cost_pos s₀ hs₀exit)
    linarith only [hds₀, hstep1, hstep2, hcost]

/-- **Sharp statewise residual bound.** If the trial table `v` (pinned on the
exit set) has relative residual `|bellman M 1 v s - v s| ≤ ε * cost s` off
the exit set, then every solution `u` satisfies
`|u s - v s| ≤ ε * potential s` at every state: the residual scale at `s`
times the state's own factor `potential s / cost s`, the undiscounted
analogue of the discounted factor `(1 - β)⁻¹`. -/
theorem abs_sub_le {u v : S → ℝ} {ε : ℝ}
    (hu : bellman M 1 u = u) (hu0 : ∀ s ∈ C.exit, u s = 0)
    (hv0 : ∀ s ∈ C.exit, v s = 0) (hε : 0 ≤ ε)
    (hres : ∀ s ∉ C.exit, |bellman M 1 v s - v s| ≤ ε * C.cost s) (s : S) :
    |u s - v s| ≤ ε * C.potential s := by
  have hres_le : ∀ s ∉ C.exit, bellman M 1 v s - v s ≤ ε * C.cost s :=
    fun t ht => (le_abs_self _).trans (hres t ht)
  have hres_ge : ∀ s ∉ C.exit, -(ε * C.cost s) ≤ bellman M 1 v s - v s :=
    fun t ht => (abs_le.mp (hres t ht)).1
  have hup := C.le_of_bellman_le (M := M) hu hu0
    (z := fun t => v t + ε * C.potential t)
    (by intro t ht; rw [hv0 t ht, C.potential_exit t ht]; simp)
    (fun t => C.bellman_shift_le (M := M) hε hres_le t) s
  have hlo := C.le_of_le_bellman (M := M) hu hu0
    (z := fun t => v t - ε * C.potential t)
    (by intro t ht; rw [hv0 t ht, C.potential_exit t ht]; simp)
    (fun t => C.le_bellman_shift (M := M) hε hres_ge t) s
  rw [abs_le]
  constructor <;> linarith only [hup, hlo]

/-- The residual bound in the form `residual scale × V s / c s`. -/
theorem abs_sub_le_div {u v : S → ℝ} {ε : ℝ}
    (hu : bellman M 1 u = u) (hu0 : ∀ s ∈ C.exit, u s = 0)
    (hv0 : ∀ s ∈ C.exit, v s = 0) (hε : 0 ≤ ε)
    (hres : ∀ s ∉ C.exit, |bellman M 1 v s - v s| ≤ ε * C.cost s)
    {s : S} (hs : s ∉ C.exit) :
    |u s - v s| ≤ (ε * C.cost s) * (C.potential s / C.cost s) := by
  have hc : C.cost s ≠ 0 := (C.cost_pos s hs).ne'
  have h := C.abs_sub_le (M := M) hu hu0 hv0 hε hres s
  refine h.trans (le_of_eq ?_)
  field_simp

/-- **Uniqueness.** The undiscounted Bellman equation has at most one
solution pinned to zero on the exit set: the residual bound at `ε = 0`.
The drift certificate replaces the discount factor `β < 1`. -/
theorem eq_of_solves {u w : S → ℝ}
    (hu : bellman M 1 u = u) (hu0 : ∀ s ∈ C.exit, u s = 0)
    (hw : bellman M 1 w = w) (hw0 : ∀ s ∈ C.exit, w s = 0) : u = w := by
  funext s
  have h := C.abs_sub_le (M := M) hu hu0 hw0 (ε := 0) (by norm_num)
    (fun t _ => by
      have ht : bellman M 1 w t - w t = 0 := by rw [congrFun hw t]; simp
      rw [ht]; simp) s
  simp only [zero_mul] at h
  have h' := abs_le.mp h
  linarith only [h'.1, h'.2]

end DriftCertificate

end MathEconLib.DynamicProgramming.StochasticBellman

end
