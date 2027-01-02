/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.RevealedPreference.Afriat
public import MathEconLib.Probability.FinDist.Map

/-!
# Coupled expenditure-gap stability

For fixed prices and finite distributions of whole observed choice tables, compare the datasets
of mean bundles. The expected absolute coupled change in an expenditure gap controls its drift.
A calibration shift shared by every observation cancels before the absolute value is taken.
A strictly cheaper closing edge of a revealed-preference chain must retain a strict margin.

This is a finite transport-plan bound, not an assertion about rationalizing individual random
choices. See Afriat (1967), DOI 10.2307/2525382, and the classical Kantorovich relaxation.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace MathEconLib.RevealedPreference

open MathEconLib.Probability

variable {L : ℕ} {T α β : Type*} [Fintype α] [Fintype β]

private theorem dot_expect_bundle (d : FinDist α) (p : Bundle L) (x : α → Bundle L) :
    dot p (d.expect x) = d.expect (fun a => dot p (x a)) := by
  classical
  simp only [dot, dotProduct, FinDist.expect, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring

private theorem gap_expect (d : FinDist α) (D : Dataset L T) (x : α → T → Bundle L)
    (hx : ∀ s, D.choice s = d.expect (fun a => x a s)) (s t : T) :
    expenditureGap D s t = d.expect (fun a => dot (D.price s) (x a s - x a t)) := by
  unfold expenditureGap
  rw [hx s, hx t, ← FinDist.expect_sub, dot_expect_bundle]

/-- Expected transport charge for changing a signed expenditure comparison under a
joint law of two entire tables. Shared shifts are removed before charging. -/
noncomputable def gapTransport (c : FinDist (α × β)) (p : Bundle L)
    (x : α → T → Bundle L) (y : β → T → Bundle L) (s t : T) : ℝ :=
  c.expect (fun z => |dot p (x z.1 s - x z.1 t) - dot p (y z.2 s - y z.2 t)|)

/-- The absolute change in mean-bundle expenditure gaps is bounded by the charge of
any coupling of the two full-table distributions. -/
theorem abs_gap_sub_le_transport
    (c : FinDist (α × β)) (D E : Dataset L T)
    (x : α → T → Bundle L) (y : β → T → Bundle L)
    (hp : E.price = D.price)
    (hx : ∀ s, D.choice s = c.expect (fun z => x z.1 s))
    (hy : ∀ s, E.choice s = c.expect (fun z => y z.2 s))
    (s t : T) :
    |expenditureGap D s t - expenditureGap E s t| ≤
      gapTransport c (D.price s) x y s t := by
  classical
  rw [gap_expect c D (fun z => x z.1) hx, gap_expect c E (fun z => y z.2) hy, hp,
    ← FinDist.expect_sub, gapTransport, abs_le]
  constructor
  · have h := c.expect_mono
      (fun z => -|dot (D.price s) (x z.1 s - x z.1 t) -
        dot (D.price s) (y z.2 s - y z.2 t)|)
      (fun z => dot (D.price s) (x z.1 s - x z.1 t) -
        dot (D.price s) (y z.2 s - y z.2 t))
      (fun z => neg_abs_le _)
    have hn (f : α × β → ℝ) : c.expect (fun z => -f z) = -c.expect f := by
      simp only [FinDist.expect, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]
    rw [hn] at h
    exact h
  · exact c.expect_mono _ _ fun z => le_abs_self _

/-- The same estimate stated with explicitly prescribed marginal laws. -/
theorem abs_gap_sub_le_of_coupling [DecidableEq α] [DecidableEq β]
    (μ : FinDist α) (ν : FinDist β) (c : FinDist (α × β))
    (hμ : c.map Prod.fst = μ) (hν : c.map Prod.snd = ν)
    (D E : Dataset L T) (x : α → T → Bundle L) (y : β → T → Bundle L)
    (hp : E.price = D.price)
    (hx : ∀ s, D.choice s = μ.expect (fun a => x a s))
    (hy : ∀ s, E.choice s = ν.expect (fun b => y b s)) (s t : T) :
    |expenditureGap D s t - expenditureGap E s t| ≤
      gapTransport c (D.price s) x y s t := by
  apply abs_gap_sub_le_transport c D E x y hp
  · intro u
    rw [hx u, ← hμ, FinDist.expect_map]
    rfl
  · intro u
    rw [hy u, ← hν, FinDist.expect_map]
    rfl

/-- A revealed path using edges whose margins pay their perturbation charges remains
a revealed path; if the closing reverse edge pays strictly, the perturbed dataset
still violates GARP and has no strictly increasing utility rationalization. -/
theorem not_garp_of_paid_path
    (D E : Dataset L T) (b : T → T → ℝ)
    (hbound : ∀ u v, |expenditureGap D u v - expenditureGap E u v| ≤ b u v)
    {s t : T}
    (hpath : Relation.ReflTransGen (fun u v => b u v ≤ expenditureGap D u v) s t)
    (hstrict : b t s < expenditureGap D t s) :
    ¬ GARP E := by
  have hpath' : RevealedPreferred E.price E.choice s t := by
    refine Relation.ReflTransGen.head_induction_on hpath ?_ ?_
    · exact revealedPreferred_refl _ _ _
    · intro u v huv _ ih
      have hgap : 0 ≤ expenditureGap E u v := by
        have hb := (abs_le.mp (hbound u v)).2
        linarith
      exact revealedPreferred_trans _ _
        (directlyRevealedPreferred_revealedPreferred _ _
          ((directlyRevealedPreferred_iff_expenditureGap_nonneg E u v).2 hgap)) ih
  have hgap : 0 < expenditureGap E t s := by
    have hb := (abs_le.mp (hbound t s)).2
    linarith
  exact fun h => h s t hpath' ((strictlyCheaperAt_iff_expenditureGap_pos E t s).2 hgap)

/-- The transport-plan charges certify failure of Afriat's regular rationalization
when a paid path retains a strictly cheaper reverse edge. -/
theorem no_regular_rationalization_of_transport
    (c : FinDist (α × β)) (D E : Dataset L T)
    (x : α → T → Bundle L) (y : β → T → Bundle L)
    (hp : E.price = D.price)
    (hx : ∀ s, D.choice s = c.expect (fun z => x z.1 s))
    (hy : ∀ s, E.choice s = c.expect (fun z => y z.2 s))
    {s t : T}
    (hpath : Relation.ReflTransGen
      (fun u v => gapTransport c (D.price u) x y u v ≤ expenditureGap D u v) s t)
    (hstrict : gapTransport c (D.price t) x y t s < expenditureGap D t s) :
    ¬ HasRegularUtilityRationalization E := by
  have hG := not_garp_of_paid_path D E
    (fun u v => gapTransport c (D.price u) x y u v)
    (abs_gap_sub_le_transport c D E x y hp hx hy) hpath hstrict
  rintro ⟨u, _, _, hi, hr⟩
  exact hG (garp_of_strictlyIncreasing_utilityRationalization E u hi hr)

/-- A common bundle offset across all observations gives zero gap transport charge. -/
theorem gapTransport_eq_zero_of_shared_shift
    (c : FinDist (α × β)) (p : Bundle L)
    (x : α → T → Bundle L) (y : β → T → Bundle L)
    (w : α × β → Bundle L)
    (h : ∀ z s, y z.2 s = x z.1 s + w z) (s t : T) :
    gapTransport c p x y s t = 0 := by
  unfold gapTransport
  have he : (fun z : α × β =>
      |dot p (x z.1 s - x z.1 t) - dot p (y z.2 s - y z.2 t)|) = fun _ => 0 := by
    funext z
    rw [h z s, h z t]
    have hs : x z.1 s + w z - (x z.1 t + w z) = x z.1 s - x z.1 t := by abel
    rw [hs, sub_self, abs_zero]
  rw [he, FinDist.expect_const]

end MathEconLib.RevealedPreference
