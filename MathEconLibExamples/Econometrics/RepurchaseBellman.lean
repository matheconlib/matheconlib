/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.BellmanAdjoint
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Differentiating a repurchase Bellman equation

Fix a consumer type and an incumbent durable. The purchase inclusive value and
the transition law are inputs. A larger system may determine both jointly with
market shares. The state index can include beliefs.

Along a differentiable solution path, all inputs, including the discount factor
and transition weights, may move. The same adjoint works for every direction
at a given point and for a given scalar objective.
-/

@[expose] public section

noncomputable section

open Filter Topology
open MathEconLib.Examples.Econometrics.BellmanAdjoint

namespace MathEconLib.Examples.Econometrics.RepurchaseBellman

variable {S : Type*} [Fintype S]

/-- Expected continuation value on the grid. Interpolation weights may be signed. -/
def expect (P : S → S → ℝ) (v : S → ℝ) (i : S) : ℝ := ∑ j, P i j * v j

/-- Keep the incumbent and receive its current flow plus discounted continuation. -/
def keep (β f : ℝ) (P : S → S → ℝ) (v : S → ℝ) (i : S) : ℝ :=
  f + β * expect P v i

/-- Inclusive value of buying versus keeping, with unit logit scale. -/
def step (β f : ℝ) (x : S → ℝ) (P : S → S → ℝ) (v : S → ℝ) (i : S) : ℝ :=
  Real.log (Real.exp (x i) + Real.exp (keep β f P v i))

/-- Probability of keeping the incumbent. -/
def retention (β f : ℝ) (x : S → ℝ) (P : S → S → ℝ) (v : S → ℝ) (i : S) : ℝ :=
  Real.exp (keep β f P v i) / (Real.exp (x i) + Real.exp (keep β f P v i))

/-- Value Jacobian at fixed grid, flow, transition law and discount factor. -/
def jacobian (β f : ℝ) (x : S → ℝ) (P : S → S → ℝ) (v : S → ℝ) (i j : S) : ℝ :=
  retention β f x P v i * β * P i j

/-- Response holding the continuation vector fixed, including the transition response. -/
def source (β f : ℝ) (x : S → ℝ) (P : S → S → ℝ) (v : S → ℝ)
    (dβ df : ℝ) (dx : S → ℝ) (dP : S → S → ℝ) (i : S) : ℝ :=
  let r := retention β f x P v i
  (1 - r) * dx i + r * (df + dβ * expect P v i + β * expect dP v i)

theorem retention_mem (β f : ℝ) (x : S → ℝ) (P : S → S → ℝ) (v : S → ℝ) (i : S) :
    retention β f x P v i ∈ Set.Ioo (0 : ℝ) 1 := by
  have he := Real.exp_pos (keep β f P v i)
  have hx := Real.exp_pos (x i)
  exact ⟨div_pos he (add_pos hx he), (div_lt_one (add_pos hx he)).mpr (lt_add_of_pos_left _ hx)⟩

/-- With nonnegative stochastic weights, ordinary discounting suffices.
For signed extrapolation use the absolute row test directly. -/
theorem rowBound_of_stochastic {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (f : ℝ) (x : S → ℝ) (P : S → S → ℝ) (v : S → ℝ)
    (hp : ∀ i j, 0 ≤ P i j) (hs : ∀ i, ∑ j, P i j = 1) :
    RowBound (jacobian β f x P v) := by
  intro i
  obtain ⟨hr, hr'⟩ := retention_mem β f x P v i
  have h := mul_nonneg hr.le hβ.1
  have hn (j : S) := abs_of_nonneg (mul_nonneg h (hp i j))
  simp only [jacobian, hn, ← Finset.mul_sum, hs, mul_one]
  exact lt_of_le_of_lt (mul_le_of_le_one_right hr.le hβ.2) hr'

theorem hasDerivAt_logAddExp {x k : ℝ → ℝ} {t dx dk : ℝ}
    (hx : HasDerivAt x dx t) (hk : HasDerivAt k dk t) :
    HasDerivAt (fun s => Real.log (Real.exp (x s) + Real.exp (k s)))
      ((1 - Real.exp (k t) / (Real.exp (x t) + Real.exp (k t))) * dx +
        Real.exp (k t) / (Real.exp (x t) + Real.exp (k t)) * dk) t := by
  have hn := (add_pos (Real.exp_pos (x t)) (Real.exp_pos (k t))).ne'
  have hd := (hx.exp.fun_add hk.exp).log hn
  convert hd using 1
  field_simp
  ring

/-- Differentiate a single update, including the response of the continuation vector. -/
theorem hasDerivAt_step
    {β f : ℝ → ℝ} {x v : ℝ → S → ℝ} {P : ℝ → S → S → ℝ} {t dβ df : ℝ}
    {dx dv : S → ℝ} {dP : S → S → ℝ}
    (hβ : HasDerivAt β dβ t) (hf : HasDerivAt f df t)
    (hx : ∀ i, HasDerivAt (fun s => x s i) (dx i) t)
    (hP : ∀ i j, HasDerivAt (fun s => P s i j) (dP i j) t)
    (hv : ∀ i, HasDerivAt (fun s => v s i) (dv i) t) (i : S) :
    HasDerivAt (fun s => step (β s) (f s) (x s) (P s) (v s) i)
      (source (β t) (f t) (x t) (P t) (v t) dβ df dx dP i +
        ∑ j, jacobian (β t) (f t) (x t) (P t) (v t) i j * dv j) t := by
  have he : HasDerivAt (fun s => expect (P s) (v s) i)
      (expect dP (v t) i + expect (P t) dv i) t := by
    unfold expect
    rw [← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun j _ => (hP i j).fun_mul (hv j)
  have hk := hf.fun_add (hβ.fun_mul he)
  have hd := hasDerivAt_logAddExp (hx i) hk
  convert hd using 1
  · rfl
  simp only [source, retention, keep, jacobian, expect, mul_assoc, ← Finset.mul_sum]
  ring


/-- Differentiate the fixed-point equation on a differentiable solution path.
The direct term may include parameter dependence outside continuation values. -/
theorem adjoint_derivative
    {β f C : ℝ → ℝ} {x v : ℝ → S → ℝ} {P : ℝ → S → S → ℝ} {t dβ df dC : ℝ}
    {dx : S → ℝ} {dP : S → S → ℝ}
    (hβ : HasDerivAt β dβ t) (hf : HasDerivAt f df t)
    (hx : ∀ i, HasDerivAt (fun s => x s i) (dx i) t)
    (hP : ∀ i j, HasDerivAt (fun s => P s i j) (dP i j) t)
    (hv : ∀ i, DifferentiableAt ℝ (fun s => v s i) t)
    (hfix : ∀ᶠ s in 𝓝 t, v s = step (β s) (f s) (x s) (P s) (v s))
    (hb : RowBound (jacobian (β t) (f t) (x t) (P t) (v t)))
    (g : S → ℝ) (hc : HasDerivAt C dC t) :
    ∃! lam, IsAdjoint (jacobian (β t) (f t) (x t) (P t) (v t)) g lam ∧
      HasDerivAt (fun s => C s + ∑ i, g i * v s i)
        (dC + ∑ i, lam i * source (β t) (f t) (x t) (P t) (v t) dβ df dx dP i) t := by
  let dv := fun i => deriv (fun s => v s i) t
  have hdv (i : S) : HasDerivAt (fun s => v s i) (dv i) t := (hv i).hasDerivAt
  have ht (i : S) : dv i = source (β t) (f t) (x t) (P t) (v t) dβ df dx dP i +
      ∑ j, jacobian (β t) (f t) (x t) (P t) (v t) i j * dv j := by
    apply (hdv i).unique
    apply (hasDerivAt_step hβ hf hx hP hdv i).congr_of_eventuallyEq
    exact hfix.mono fun s hs => congrFun hs i
  obtain ⟨lam, ha, hu⟩ := existsUnique_adjoint hb g
  refine ⟨lam, ⟨ha, ?_⟩, fun other ho => hu other ho.1⟩
  rw [← pullback ha ht]
  exact hc.fun_add (HasDerivAt.fun_sum fun i _ => (hdv i).const_mul (g i))

end MathEconLib.Examples.Econometrics.RepurchaseBellman
