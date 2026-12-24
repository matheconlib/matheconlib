/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.GameTheory.Stochastic.UniformTransfer

/-!
# Tests for the uniform-payoff transfer certificate

Three controls.

* **Positive control.** In the switch game, the always-`true` and always-`false`
  profiles have constant streams `1` and `0`. The general transport lemma
  `discounted_le_add_of_average_le_add_uniform`, applied with `ε = 1`, `B = 1`, `N = 1`,
  reduces via `discounted_const` to the constant inequality `1 ≤ 0 + (1 + 2 * 1 * 1 * l)`.
* **Falsifier control.** The single-spike stream (value `2` at date `0`, zero afterwards)
  satisfies the average hypothesis at `ε = 1`, `N = 2`, but its discounted payoff at
  `l = 3 / 4` is `3 / 2 > 1`: the transport with error `ε` alone is false, so the
  `2 * B * N * l` term in `discounted_le_add_of_average_le_add_uniform` is load-bearing.
* **Boundary notes.** The transport is stated for `l ∈ (0, 1)`. At `l = 0` every
  discounted payoff is `0` whatever the stream (checked below), so the statement would
  be vacuous there; the spike falsifier bites as `l → 1` *inside* the interval, which
  is the point. At `N = 0` the average hypothesis includes `n = 0`, where
  `average x 0 = 0` by convention, so it reduces to `0 ≤ ε` and no restriction on `N`
  is needed.
-/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.GameTheory MathEconLib.GameTheory.Stochastic

namespace MathEconLibTest.GameTheory.Stochastic

/-! ### The switch game -/

/-- A one-state, one-player game with two actions. Action `true` pays one, action
`false` pays zero, and the state never changes. -/
def switchGame : Game (fun _ _ : Unit => Bool) where
  transition _ _ := FinDist.pure ()
  stageGame _ := ⟨fun _ a ↦ cond (a ()) 1 0⟩

/-- The profile that always plays `b`. -/
def always (b : Bool) : Profile (fun _ _ : Unit => Bool) := fun _ _ _ ↦ FinDist.pure b

theorem switchGame_stage (b : Bool) (t : ℕ) (h : History (fun _ _ : Unit => Bool)) :
    switchGame.stage (always b) () t h () = cond b 1 0 := by
  induction t generalizing h with
  | zero =>
    have jl : jointLaw (always b) h () = FinDist.pure (fun _ ↦ b) :=
      FinDist.productD_pure _
    rw [Game.stage, jl, FinDist.expect_pure]
    rfl
  | succ t ih =>
    have jl : jointLaw (always b) h () = FinDist.pure (fun _ ↦ b) :=
      FinDist.productD_pure _
    have next (a : JointAction (fun _ _ : Unit => Bool) ()) :
        switchGame.transition () a = FinDist.pure () := rfl
    simp only [Game.stage, jl, next, ih, FinDist.expect_const]

theorem switchGame_stream (b : Bool) (t : ℕ) :
    switchGame.stream () (always b) () t = cond b 1 0 :=
  switchGame_stage b t []

theorem switchGame_stream_true :
    switchGame.stream () (always true) () = fun _ ↦ (1 : ℝ) :=
  funext fun t ↦ switchGame_stream true t

theorem switchGame_stream_false :
    switchGame.stream () (always false) () = fun _ ↦ (0 : ℝ) :=
  funext fun t ↦ switchGame_stream false t

/-- Every stage payoff of the switch game is `0` or `1`, so `1` bounds every stream. -/
theorem switchGame_stream_abs_le (ρ : Profile (fun _ _ : Unit => Bool)) (s : Unit)
    (i : Unit) (t : ℕ) : |switchGame.stream s ρ i t| ≤ 1 := by
  apply switchGame.abs_stream_le_of_forall (B := 1) (σ := ρ)
  intro s i a
  change |(cond (a ()) (1 : ℝ) 0)| ≤ 1
  cases h : a () <;> norm_num [h]

/-! ### Positive control: constant streams through the transport lemma -/

/-- The average of a constant stream is the constant, at every positive horizon. -/
theorem average_const (c : ℝ) {n : ℕ} (hn : 0 < n) : average (fun _ ↦ c) n = c := by
  simp only [average, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr hn.ne')

/-- The worked instance `a = 1`, `b = 0`, `ε = 1`, `B = 1`, `N = 1`, proved end-to-end
through `discounted_le_add_of_average_le_add_uniform`: the lemma's conclusion for the
two constant streams reduces, via `discounted_const`, to an inequality between
constants. -/
example {l : ℝ} (hl : l ∈ Set.Ioo 0 1) :
    (1 : ℝ) ≤ 0 + (1 + 2 * 1 * 1 * l) := by
  have key := discounted_le_add_of_average_le_add_uniform (G := switchGame) (B := 1) (ε := 1)
    (N := 1) (σ := always true) (τ := always false) (by norm_num)
    (fun ρ s i t ↦ switchGame_stream_abs_le ρ s i t)
    (fun s i n hn ↦ by
      rw [switchGame_stream_true, switchGame_stream_false, average_const 1 hn,
        average_const 0 hn]
      norm_num) () () hl
  rw [switchGame_stream_true, switchGame_stream_false,
    discounted_const 1 hl.1 hl.2.le, discounted_const 0 hl.1 hl.2.le] at key
  simpa using key

/-! ### Falsifier control: the single spike -/

/-- The single-spike stream: value `2` at date `0`, zero afterwards. -/
def spike : ℕ → ℝ := fun t ↦ if t = 0 then 2 else 0

theorem spike_eq_zero {b : ℕ} (hb : b ≠ 0) : spike b = 0 := by simp [spike, hb]

theorem spike_sum {n : ℕ} (hn : 0 < n) : ∑ t ∈ Finset.range n, spike t = 2 := by
  refine Finset.sum_eq_single 0 (fun b _ hb ↦ spike_eq_zero hb) (fun h ↦ ?_)
  · exact (h (Finset.mem_range.mpr hn)).elim

/-- The spike satisfies the average hypothesis at `ε = 1` for all `n ≥ 2`:
its average is `2 / n ≤ 1`. -/
theorem spike_average {n : ℕ} (hn : 2 ≤ n) :
    average spike n ≤ average (fun _ ↦ (0 : ℝ)) n + 1 := by
  have h1 : average spike n = 2 / (n : ℝ) := by
    simp only [average, spike_sum (show 0 < n by omega)]
  have h2 : average (fun _ ↦ (0 : ℝ)) n = 0 := by simp [average]
  rw [h1, h2, zero_add]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [div_le_iff₀ hn0]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- At `l = 3 / 4` the spike's discounted payoff is `3 / 2`: only the date-zero term
survives, with weight `3 / 4`. -/
theorem spike_discounted : discounted spike (3 / 4 : ℝ) = 3 / 2 := by
  unfold discounted
  rw [tsum_eq_single 0 (f := fun t : ℕ ↦ (3 / 4 : ℝ) * (1 - 3 / 4) ^ t * spike t)]
  · norm_num [spike]
  · intro b hb
    simp only [spike_eq_zero hb, mul_zero]

/-- **The transport with error `ε` alone is false.** The spike satisfies the average
hypothesis at `ε = 1`, `N = 2` (`spike_average`), yet at `l = 3 / 4` its discounted
payoff exceeds the comparison stream's by `3 / 2 > 1`. Hence the `2 * B * N * l` term
in `discounted_le_add_of_average_le_add_uniform` cannot be dropped. -/
theorem spike_not_transportable :
    ¬ ∀ l ∈ Set.Ioo (0 : ℝ) 1,
      discounted spike l ≤ discounted (fun _ ↦ (0 : ℝ)) l + 1 := by
  intro h
  have h34 := h (3 / 4) ⟨by norm_num, by norm_num⟩
  rw [spike_discounted, discounted_const 0 (by norm_num) (by norm_num)] at h34
  norm_num at h34

/-- At `l = 0` every weight vanishes, so discounting sees nothing; the transport is
stated on the open interval because that is where it has content. -/
example : discounted spike 0 = 0 := by simp [discounted]

/-! ### The equilibrium-facing corollary on the switch game -/

/-- Always playing `true` is average-certified with `ε = 0` at any cutoff: the
incumbent's stream is constantly `1`, and no deviation's stream ever exceeds `1`. -/
theorem switchGame_average_certificate (N : ℕ) :
    UniformAverageCertificate switchGame (always true) N 0 := by
  intro s i τ _ n hn
  have hle : ∀ t, switchGame.stream () τ () t ≤ 1 :=
    fun t ↦ le_trans (le_abs_self _) (switchGame_stream_abs_le τ () () t)
  by_cases hn0 : n = 0
  · simp [average, hn0]
  · have hsum : ∑ t ∈ Finset.range n, switchGame.stream () τ () t ≤ (n : ℝ) := by
      calc ∑ t ∈ Finset.range n, switchGame.stream () τ () t
          ≤ ∑ _t ∈ Finset.range n, (1 : ℝ) :=
            Finset.sum_le_sum fun t _ ↦ hle t
        _ = (n : ℝ) := by simp
    have havg : average (switchGame.stream () τ ()) n ≤ 1 := by
      simp only [average]
      rw [div_le_iff₀ (by exact_mod_cast (Nat.pos_of_ne_zero hn0) : (0 : ℝ) < n)]
      simpa using hsum
    have hσ : average (switchGame.stream () (always true) ()) n = 1 := by
      rw [switchGame_stream_true]
      exact average_const 1 (Nat.pos_of_ne_zero hn0)
    rw [hσ, add_zero]
    exact havg

/-- The transported certificate for the switch game, obtained from
`uniform_transfer_certificate`: always playing `true` is discounted-certified against
every unilateral deviation, with error `2 * B * 1 * l` for the bound `B` of
`Game.stage_bound`. -/
example : ∃ B : ℝ, 0 ≤ B ∧
    UniformTransferCertificate switchGame (always true) B 1 0 :=
  uniform_transfer_certificate (G := switchGame) (N := 1) (ε := 0) (by norm_num) _
    (switchGame_average_certificate 1)

end MathEconLibTest.GameTheory.Stochastic
