/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.GameTheory.Strategic.BestResponse
public import MathEconLib.Probability.FinDist.Expect
public import MathEconLib.Probability.FinDist.Simplex

/-!
# Verifying a specified signaling profile by its support

A strategy can determine both an outcome distribution and the scores of the outcomes.
If an upper bound on the support is attainable, `mem_bestResponses_iff_support_scores`
tests a best response without comparing the proposed strategy to every deviation.
`isNash_iff_support_scores` applies this test to every player.

In the example, two senders simultaneously choose state-dependent lotteries. Conditional
on the binary state, the messages are independent. Given the policies and both messages,
a receiver guesses the state, maximizing accuracy under a uniform prior. The receiver
can randomize among optimal guesses, even at null cells. Sender `i` is paid only for
a correct guess in state `i`; payoffs are in conditional units (twice the ex ante payoffs).
Either sender can reveal the state, so the cap is attainable. A profile is Nash iff
at least one sender separates the states by disjoint message supports.

This example uses the policy timing of Hossain et al. (2024) and the support argument
of Wang (2026). It is a binary illustration, not the constraint reduction or a complexity
result. The support criterion does not require the binary model.

## References

* Safwan Hossain, Tonghan Wang, Tao Lin, Yiling Chen, David C. Parkes and Haifeng Xu
  (2024), [*Multi-Sender Persuasion: A Computational Perspective*](https://proceedings.mlr.press/v235/hossain24c.html),
  ICML, PMLR 235, 18944–18971, Definitions 1–2.
* Yuanhongde Wang (2026), *Verifying Nash equilibrium in multi-sender persuasion*,
  [preprint](https://doi.org/10.5281/zenodo.25226399), §§2–3.
-/

noncomputable section

open Finset MathEconLib.Probability MathEconLib.GameTheory

namespace MathEconLib.Examples.GameTheory.TwoSenderPersuasion

/-- If a player can attain a common score cap, a strategy is a best response precisely
when every outcome in its support attains that cap. Both the law and the scores may
depend on the player's entire strategy, and off-support scores are unrestricted. -/
public theorem mem_bestResponses_iff_support_scores
    {I Z : Type*} {A : I → Type*} [DecidableEq I] [Fintype Z]
    (G : StrategicGame I A ℝ) (i : I) (σ : ∀ j, A j)
    (μ : A i → FinDist Z) (score : A i → Z → ℝ) {K : ℝ}
    (hpay : ∀ p, G.payoff i (Function.update σ i p) = (μ p).expect (score p))
    (hcap : ∀ p z, 0 < (μ p).pmf z → score p z ≤ K)
    (hattain : ∃ p, (μ p).expect (score p) = K) (p : A i) :
    p ∈ G.bestResponses i σ ↔ ∀ z, 0 < (μ p).pmf z → score p z = K := by
  have cap (q : A i) : (μ q).expect (score q) ≤ K :=
    ((μ q).expect_mono_of_support _ (fun _ ↦ K)
      (fun z hz ↦ hcap q z (mem_filter.mp hz).2)).trans_eq ((μ q).expect_const _)
  simp only [StrategicGame.mem_bestResponses, hpay]
  constructor
  · rintro h z hz
    obtain ⟨q, hq⟩ := hattain
    have hs : ∀ t ∈ (μ p).support, (μ p).pmf t * score p t ≤ (μ p).pmf t * K :=
      fun t ht ↦ mul_le_mul_of_nonneg_left (hcap p t (mem_filter.mp ht).2) ((μ p).nonneg t)
    have heq : (μ p).expect (score p) = (μ p).expect (fun _ ↦ K) :=
      ((cap p).antisymm (hq.symm.le.trans (h q))).trans ((μ p).expect_const K).symm
    simp only [FinDist.expect_eq_sum_support, smul_eq_mul] at heq
    exact mul_left_cancel₀ hz.ne' ((sum_eq_sum_iff_of_le hs).mp heq z
      (mem_filter.mpr ⟨mem_univ _, hz⟩))
  · intro h q
    exact (cap q).trans <| ((μ p).expect_const K).symm.le.trans
      ((μ p).expect_mono_of_support _ _ fun z hz ↦ (h z (mem_filter.mp hz).2).ge)

/-- Check a specified profile by testing each incumbent strategy only on its own
support. The outcome type, attainable bound and scoring rule can vary by player. -/
public theorem isNash_iff_support_scores
    {I : Type*} {A Z : I → Type*} [DecidableEq I] [∀ i, Fintype (Z i)]
    (G : StrategicGame I A ℝ) (σ : ∀ i, A i)
    (μ : ∀ i, A i → FinDist (Z i)) (score : ∀ i, A i → Z i → ℝ) {K : I → ℝ}
    (hpay : ∀ i p, G.payoff i (Function.update σ i p) = (μ i p).expect (score i p))
    (hcap : ∀ i p z, 0 < (μ i p).pmf z → score i p z ≤ K i)
    (hattain : ∀ i, ∃ p, (μ i p).expect (score i p) = K i) :
    G.IsNash σ ↔ ∀ i z, 0 < (μ i (σ i)).pmf z → score i (σ i) z = K i := by
  rw [StrategicGame.isNash_iff_mem_bestResponses]
  exact forall_congr' fun i ↦ mem_bestResponses_iff_support_scores G i σ (μ i) (score i)
    (hpay i) (hcap i) (hattain i) (σ i)

/-! ### A two-sender verification problem -/

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- A profile specifies a message distribution for each sender and state. -/
public abbrev Profile (M : Type*) [Fintype M] := Bool → Bool → FinDist M

/-- Joint message law conditional on the state. -/
@[expose] public def messages (σ : Profile M) (s : Bool) : FinDist (Bool → M) :=
  FinDist.productD (fun j ↦ σ j s)

/-- Under a uniform prior, only guesses with maximal likelihood can receive positive
probability. No normalization is needed at a null cell. -/
public structure Receiver (M : Type*) [Fintype M] [DecidableEq M] where
  guess : Profile M → (Bool → M) → FinDist Bool
  optimal : ∀ σ z s, 0 < (guess σ z).pmf s → ∀ t, (messages σ t).pmf z ≤ (messages σ s).pmf z

/-- A receiver that flips a fair coin at ties, including off the path. -/
@[expose] public def fairReceiver (M : Type*) [Fintype M] [DecidableEq M] : Receiver M where
  guess σ z :=
    if (messages σ false).pmf z < (messages σ true).pmf z then FinDist.pure true
    else if (messages σ true).pmf z < (messages σ false).pmf z then FinDist.pure false
    else FinDist.uniform
  optimal := by
    intro σ z s hs t
    split_ifs at hs with h h'
    · cases s
      · simp at hs
      · cases t
        · exact h.le
        · exact le_rfl
    · cases s
      · cases t
        · exact le_rfl
        · exact h'.le
      · simp at hs
    · cases s <;> cases t <;> first | exact le_rfl | exact le_of_not_gt h | exact le_of_not_gt h'

/-- Each sender scores the probability of a correct guess in that sender's state. -/
@[expose] public def game (R : Receiver M) : StrategicGame Bool (fun _ ↦ Bool → FinDist M) ℝ where
  payoff i σ := (messages σ i).expect fun z ↦ (R.guess σ z).pmf i

private lemma certain (R : Receiver M) (σ : Profile M) (z : Bool → M) (i : Bool)
    (hi : 0 < (messages σ i).pmf z) (ho : (messages σ (!i)).pmf z = 0) :
    (R.guess σ z).pmf i = 1 := by
  have hz : (R.guess σ z).pmf (!i) = 0 := by
    refine le_antisymm (le_of_not_gt fun hp ↦ ?_) ((R.guess σ z).nonneg _)
    exact hi.not_ge ((R.optimal σ z (!i) hp i).trans_eq ho)
  have h := (R.guess σ z).sum_one
  rw [Fintype.sum_bool] at h
  cases i <;> simp only [Bool.not_false, Bool.not_true] at hz <;>
    simpa only [hz, zero_add, add_zero] using h

omit [DecidableEq M] in
private lemma messages_pos (σ : Profile M) (s : Bool) (z : Bool → M) :
    0 < (messages σ s).pmf z ↔ ∀ j, 0 < (σ j s).pmf (z j) := by
  change 0 < ∏ j, (σ j s).pmf (z j) ↔ _
  constructor
  · intro h j
    exact lt_of_le_of_ne ((σ j s).nonneg _) fun he ↦
      h.ne' (Finset.prod_eq_zero (mem_univ j) he.symm)
  · exact fun h ↦ prod_pos fun j _ ↦ h j

variable [Nontrivial M]

/-- A sender can use two distinct labels to reveal the state regardless of the other policy. -/
private lemma attainable (R : Receiver M) (σ : Profile M) (i : Bool) :
    ∃ p, (game R).payoff i (Function.update σ i p) = 1 := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne M
  let p := fun s : Bool ↦ FinDist.pure (if s then a else b)
  let τ := Function.update σ i p
  refine ⟨p, ?_⟩
  change (messages τ i).expect (fun z ↦ (R.guess τ z).pmf i) = 1
  have hs (z) (hz : 0 < (messages τ i).pmf z) : (R.guess τ z).pmf i = 1 := by
    apply certain R τ z i hz
    refine le_antisymm (le_of_not_gt fun hp ↦ ?_) ((messages τ (!i)).nonneg z)
    have h := (messages_pos τ i z).mp hz i
    have k := (messages_pos τ (!i) z).mp hp i
    cases i <;> simp [τ, p] at h k <;> exact hab (by grind)
  refine Eq.trans ?_ ((messages τ i).expect_const (1 : ℝ))
  rw [FinDist.expect_eq_sum_support, FinDist.expect_eq_sum_support]
  exact sum_congr rfl fun z hz ↦ by rw [hs z (mem_filter.mp hz).2]

/-- At equilibrium one sender must reveal the state. The support test covers
arbitrary stochastic deviations and any optimal receiver randomization. -/
public theorem isNash_iff_separates (R : Receiver M) (σ : Profile M) :
    (game R).IsNash σ ↔ ∃ j, ∀ m, ¬ (0 < (σ j false).pmf m ∧ 0 < (σ j true).pmf m) := by
  have hn := isNash_iff_support_scores (Z := fun _ ↦ Bool → M) (game R) σ
    (fun i p ↦ messages (Function.update σ i p) i)
    (fun i p z ↦ (R.guess (Function.update σ i p) z).pmf i)
    (K := fun _ ↦ 1) (fun _ _ ↦ rfl) (fun i _ _ _ ↦ FinDist.pmf_le_one _ i)
    (attainable R σ)
  simp only [Function.update_eq_self] at hn
  rw [hn]
  constructor
  · intro h
    by_contra! hoverlap
    choose z hz using hoverlap
    have hf := h false z ((messages_pos σ false z).mpr fun j ↦ (hz j).1)
    have ht := h true z ((messages_pos σ true z).mpr fun j ↦ (hz j).2)
    rw [FinDist.eq_pure_of_pmf_eq_one hf] at ht
    simp at ht
  · rintro ⟨j, hj⟩ i z hz
    apply certain R σ z i hz
    refine le_antisymm (le_of_not_gt fun hp ↦ ?_) ((messages σ (!i)).nonneg z)
    have h := (messages_pos σ i z).mp hz j
    have k := (messages_pos σ (!i) z).mp hp j
    cases i
    · exact hj _ ⟨h, k⟩
    · exact hj _ ⟨k, h⟩

/-- With binary messages, the first sender reveals the state if `reveal` is true.
Otherwise both pool at the same label. The test is independent of the receiver's ties. -/
example (R : Receiver Bool) (reveal : Bool) :
    (game R).IsNash (fun j s ↦ FinDist.pure (if j = false ∧ reveal then s else false)) ↔
      reveal = true := by
  rw [isNash_iff_separates]
  cases reveal
  · refine iff_of_false ?_ (by decide)
    rintro ⟨j, hj⟩
    exact hj false (by simp)
  · refine iff_of_true ⟨false, ?_⟩ rfl
    intro m
    cases m <;> simp

end MathEconLib.Examples.GameTheory.TwoSenderPersuasion

end
