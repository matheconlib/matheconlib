/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.GameTheory.Strategic.BestResponse
public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Competitive disclosure against a pooling rival

Two senders with independent binary qualities commit to signal kernels before learning
their qualities. The principal selects the higher posterior mean, splitting ties equally.
The selected sender receives one; the other receives zero. If the rival pools at score
`c` and the sender's success probability is `0 < p ≤ c < 1`, the supremum win probability
is `p / c`, but no finite signal kernel attains it. This holds for every fixed finite
alphabet with at least two messages, not just a menu of deterministic disclosures.

For `p > c`, pooling wins for sure. Thus `poolingRival_value_and_attainment` gives the
sharp value on both sides of the cutoff. At a positive posterior equal to the cutoff,
the strict comparison used below only needs the tie share to be less than one. Awarding
all ties to the sender instead allows the split between scores `c` and `0` with mass
`p / c` at `c` when `p ≤ c`. The formal statements use equal tie splitting.

The deviation is the dilution test of Wang, §3, applied to the whole prior as one cell:
mark all successes and just enough failures to score `z > c`. Here the upper group has
mean one. We construct the kernel rather than assume the marked-payoff test (8).
The strict upper bound uses Bayes' rule and the tie share, not a continuity assumption.
For `p ≤ c`, no profile with this pooling rival is Nash. This is not Theorem 1:
it neither settles general existence nor proves the welfare bound. We do
not model deviations to arbitrary measurable signal spaces or the §5 equilibrium family.

## References

* Yuanhongde Wang (2026), *A Sharp Welfare Bound for Competitive Information Disclosure*,
  independent preprint v1.0.0, §3, proof of Lemma 3, and §5, proof of Lemma 5.
  [Preprint](https://doi.org/10.5281/zenodo.25530422).
  [Source](https://github.com/zianyan233/sharp-competitive-information-disclosure):
  `Disclosure.Cell.dilute` and `Disclosure.Cell.rational_limit` in `lean/Disclosure/Marking.lean`
  prove conditional scalar steps. The affine comparison in §5 motivates the upper bound;
  here the bound is strict rather than attained.
* S. Banerjee, K. Munagala, Y. Shen and K. Wang (2026), *The Price of Competitive
  Information Disclosure*, [accepted manuscript](https://arxiv.org/abs/2504.10459v3),
  §§2.1–2.3 and the §6 question about improving Theorem 5.1.
-/

open MathEconLib.GameTheory MathEconLib.Probability

namespace MathEconLib.Examples.GameTheory.DisclosureAgainstPooling

noncomputable section

variable {M : Type*} [Fintype M]

private def share (x c : ℝ) : ℝ :=
  if c < x then 1 else if x = c then 1 / 2 else 0

-- A zero-mass message contributes zero, irrespective of the totalized quotient.
private def win (π : FinDist Bool) (c : ℝ) (K : Bool → FinDist M) : ℝ :=
  (π.finMixture K).expect fun m ↦ share (π true * K true m / π.finMixture K m) c

private lemma mass (π : FinDist Bool) (K : Bool → FinDist M) (m : M) :
    π.finMixture K m = π true * K true m + π false * K false m := by
  rw [← FinDist.pmf_eq_coe, FinDist.finMixture_pmf, Fintype.sum_bool]
  rfl

-- The affine bound is strict at every positive posterior, including the tie.
private lemma strict_bound (π : FinDist Bool) {c : ℝ} (hp : 0 < π true) (hc : 0 < c)
    (K : Bool → FinDist M) : win π c K < π true / c := by
  let μ := π.finMixture K
  let q := fun m ↦ π true * K true m
  have hq (m : M) : 0 ≤ q m := mul_nonneg hp.le ((K true).nonneg m)
  have strict (m : M) (h : 0 < q m) :
      μ m * share (q m / μ m) c * c < q m := by
    have hm : 0 < μ m := by
      unfold μ
      rw [mass]
      exact add_pos_of_pos_of_nonneg h (mul_nonneg (π.nonneg false) ((K false).nonneg m))
    unfold share
    split_ifs with hwin htie
    · simpa [mul_comm] using (lt_div_iff₀ hm).mp hwin
    · have he := (div_eq_iff hm.ne').mp htie
      linarith
    · simpa using h
  apply (lt_div_iff₀ hc).mpr
  unfold win
  simp only [FinDist.expect_eq_sum, smul_eq_mul, Finset.sum_mul, FinDist.pmf_eq_coe]
  have hsum : ∑ m, q m = π true := by
    unfold q
    rw [← Finset.mul_sum, show ∑ m, K true m = 1 from (K true).sum_one, mul_one]
  refine lt_of_lt_of_eq (Finset.sum_lt_sum ?_ ?_) hsum
  · intro m _
    change μ m * share (q m / μ m) c * c ≤ q m
    rcases (hq m).eq_or_lt with h | h
    · simp [← h, share, hc.not_gt, hc.ne]
    · exact (strict m h).le
  · obtain ⟨m, hm⟩ := (K true).exists_pmf_pos
    exact ⟨m, Finset.mem_univ m, strict m (mul_pos hp hm)⟩

variable [Nontrivial M]

-- Implement the marked posterior by an ex ante lottery conditional on failure.
private lemma dilute (π : FinDist Bool) {c z : ℝ} (hp : 0 < π true)
    (hpc : π true ≤ c) (hz : c < z) (hz1 : z < 1) :
    ∃ K : Bool → FinDist M, π true / z ≤ win π c K := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne M
  have hpz := hpc.trans_lt hz
  have hz0 := hp.trans hpz
  have htotal : π true + π false = 1 := by
    simpa only [Fintype.sum_bool, FinDist.pmf_eq_coe] using π.sum_one
  have hf : 0 < π false := by linarith
  let θ : unitInterval := ⟨π true * (1 - z) / (π false * z),
    div_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hz1.le)) (mul_pos hf hz0).le,
    (div_le_iff₀ (mul_pos hf hz0)).mpr (by nlinarith)⟩
  let K : Bool → FinDist M := fun v ↦
    if v then FinDist.pure a else FinDist.mixture θ (FinDist.pure a) (FinDist.pure b)
  have ha : K true a = 1 := FinDist.pure_pmf_self a
  have hb : K false a = θ := by
    simp [K, ← FinDist.pmf_eq_coe, FinDist.mixture_pmf, FinDist.pure_pmf, hab.symm]
  have hm : π.finMixture K a = π true / z := by
    rw [mass, ha, hb]
    dsimp [θ]
    field_simp
    ring
  have hx : π true * K true a / π.finMixture K a = z := by
    rw [ha, mul_one, hm]
    field_simp
  refine ⟨K, ?_⟩
  unfold win
  rw [FinDist.expect_eq_sum]
  refine le_trans ?_ (Finset.single_le_sum (f := fun m ↦
    (π.finMixture K).pmf m • share (π true * K true m / π.finMixture K m) c)
    ?_ (Finset.mem_univ a))
  · rw [hx, FinDist.pmf_eq_coe, hm]
    simp [share, hz]
  · intro m _
    rw [smul_eq_mul]
    apply mul_nonneg ((π.finMixture K).nonneg m)
    unfold share
    split_ifs <;> norm_num

-- As in the threshold argument, choose a score strictly above the cutoff. We need
-- neither an attained optimum nor a right-continuous win function at a tie.
private lemma win_lub (π : FinDist Bool) {c : ℝ} (hp : 0 < π true)
    (hpc : π true ≤ c) (hc : c < 1) :
    IsLUB (Set.range (win (M := M) π c)) (π true / c) := by
  have hc0 := hp.trans_le hpc
  refine ⟨?_, ?_⟩
  · rintro _ ⟨K, rfl⟩
    exact (strict_bound π hp hc0 K).le
  · intro B hB
    have above (z : ℝ) (hz : c < z) (hz1 : z < 1) : π true / z ≤ B := by
      obtain ⟨K, hK⟩ := dilute (M := M) π hp hpc hz hz1
      exact hK.trans (hB ⟨K, rfl⟩)
    obtain ⟨u, hu, hu1⟩ := exists_between hc
    have hB0 := (div_pos hp (hc0.trans hu)).trans_le (above u hu hu1)
    by_contra! h
    have hratio : c < π true / B :=
      (lt_div_iff₀ hB0).mpr (by rw [mul_comm]; exact (lt_div_iff₀ hc0).mp h)
    obtain ⟨z, hz, hz'⟩ := exists_between (lt_min hc hratio)
    have ⟨hz1, hzB⟩ := lt_min_iff.mp hz'
    exact (not_lt_of_ge (above z hz hz1)) ((lt_div_iff₀ (hc0.trans hz)).mpr
      (by rw [mul_comm]; exact (lt_div_iff₀ hB0).mp hzB))

/-- When the rival pools at an interior score `c`, the supremum win probability is
`min 1 (p / c)` for prior success probability `p > 0`. It is attained exactly when `c < p`.
The alphabet may be any fixed finite type with at least two messages. -/
public theorem poolingRival_value_and_attainment (π : FinDist Bool) {c : ℝ}
    (hp : 0 < π true) (hc : 0 < c) (hc1 : c < 1) :
    let W := fun K : Bool → FinDist M ↦ (π.finMixture K).expect fun m ↦
      let x := π true * K true m / π.finMixture K m
      if c < x then (1 : ℝ) else if x = c then 1 / 2 else 0
    IsLUB (Set.range W) (min 1 (π true / c)) ∧
      (min 1 (π true / c) ∈ Set.range W ↔ c < π true) := by
  classical
  change IsLUB (Set.range (win (M := M) π c)) (min 1 (π true / c)) ∧
    (min 1 (π true / c) ∈ Set.range (win (M := M) π c) ↔ c < π true)
  rcases le_or_gt (π true) c with h | h
  · rw [min_eq_right ((div_le_one hc).mpr h)]
    refine ⟨win_lub π hp h hc1, ?_⟩
    exact ⟨fun ⟨K, hK⟩ ↦ ((strict_bound π hp hc K).ne hK).elim,
      fun h' ↦ (h.not_gt h').elim⟩
  · rw [min_eq_left ((one_le_div hc).mpr h.le)]
    obtain ⟨a⟩ := (inferInstance : Nonempty M)
    have att : (1 : ℝ) ∈ Set.range (win (M := M) π c) := by
      refine ⟨fun _ ↦ FinDist.pure a, ?_⟩
      simp [win, FinDist.finMixture_const, FinDist.expect_pure, share, h]
    refine ⟨?_, iff_of_true att h⟩
    apply IsGreatest.isLUB
    refine ⟨att, ?_⟩
    rintro _ ⟨K, rfl⟩
    unfold win
    conv_rhs => rw [← (π.finMixture K).expect_const (1 : ℝ)]
    apply FinDist.expect_mono
    intro m
    unfold share
    split_ifs <;> norm_num

/-- Against any uninformative rival kernel, the sender with the weakly lower prior mean
has supremum selection probability `p / c` and an empty best-response set when both
means are interior. Actions are stochastic kernels, not reports chosen after observing
the quality. Only positive-mass messages are relevant to either expectation. In particular,
this excludes the supplied profile from Nash equilibrium, even when the priors coincide. -/
public theorem poolingRival_value_and_empty_bestResponses
    (π : Bool → FinDist Bool) (σ : Bool → Bool → FinDist M) (i : Bool)
    (hpool : σ (!i) false = σ (!i) true)
    (hp : 0 < π i true) (hpc : π i true ≤ π (!i) true) (hc : π (!i) true < 1) :
    let score := fun (j : Bool) (K : Bool → FinDist M) (m : M) ↦
      π j true * K true m / (π j).finMixture K m
    let G : StrategicGame Bool (fun _ ↦ Bool → FinDist M) ℝ :=
      ⟨fun j s ↦ ((π j).finMixture (s j)).expect fun m ↦
        ((π (!j)).finMixture (s (!j))).expect fun n ↦
          let x := score j (s j) m
          let y := score (!j) (s (!j)) n
          if y < x then 1 else if x = y then 1 / 2 else 0⟩
    IsLUB (Set.range fun K ↦ G.payoff i (Function.update σ i K)) (π i true / π (!i) true) ∧
      G.bestResponses i σ = ∅ ∧ ¬ G.IsNash σ := by
  intro score G
  have hm : (π (!i)).finMixture (σ (!i)) = σ (!i) true := by
    have hconst : σ (!i) = fun _ ↦ σ (!i) true := by
      funext b
      cases b
      · exact hpool
      · rfl
    exact (congrArg (π (!i)).finMixture hconst).trans (FinDist.finMixture_const _ _)
  have rival (x : ℝ) :
      ((π (!i)).finMixture (σ (!i))).expect (fun n ↦ share x (score (!i) (σ (!i)) n)) =
        share x (π (!i) true) := by
    rw [hm]
    conv_rhs => rw [← (σ (!i) true).expect_const (share x (π (!i) true))]
    rw [FinDist.expect_eq_sum_support, FinDist.expect_eq_sum_support]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn' : 0 < σ (!i) true n := (Finset.mem_filter.mp hn).2
    have he : score (!i) (σ (!i)) n = π (!i) true := by
      dsimp [score]
      rw [hm, mul_div_cancel_right₀ _ hn'.ne']
    rw [he]
  have hne : (!i) ≠ i := by cases i <;> decide
  have payoff (K : Bool → FinDist M) :
      G.payoff i (Function.update σ i K) = win (π i) (π (!i) true) K := by
    simp only [G, Function.update_self, Function.update_of_ne hne]
    exact congrArg ((π i).finMixture K).expect (funext fun m ↦ rival (score i K m))
  have lub := win_lub (M := M) (π i) hp hpc hc
  have hempty : G.bestResponses i σ = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun K hK ↦ ?_
    have hbest := (G.mem_bestResponses i σ K).mp hK
    simp only [payoff] at hbest
    apply (strict_bound (π i) hp (hp.trans_le hpc) K).not_ge
    apply lub.2
    rintro _ ⟨L, rfl⟩
    exact hbest L
  refine ⟨by simpa only [funext payoff] using lub, hempty, fun hN ↦ ?_⟩
  have hmem := (G.isNash_iff_mem_bestResponses σ).mp hN i
  rw [hempty] at hmem
  exact hmem

end

end MathEconLib.Examples.GameTheory.DisclosureAgainstPooling
