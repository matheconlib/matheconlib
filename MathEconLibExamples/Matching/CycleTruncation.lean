/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.Matching.Classical.Marriage.Truncation
public import MathEconLibExamples.Matching.UnbalancedMarriage

/-!
# Safe truncation on a four-agent marriage cycle

A stable rule may use an outsider's report to choose between stable outcomes. In
`UnbalancedMarriage.market`, either man 0 or woman 0 can nevertheless raise the
outside option just below the true first choice. This helps strictly at the reference
profile and never hurts as man 2's report varies. The deviator is chosen **before**
that report varies. No particular tie-breaking rule or algorithm is assumed.

The forcing argument also works in larger markets. We use only the comparisons
needed for two potential blocking pairs, not all four top-two rankings. Unlike the
paper's reference lists with the outside option last, both women here prefer being
single to man 2. This is allowed on the unrestricted domain.

We use partial matchings and `none` rather than a single involution with fixed points.
This covers the truncation part of Lemma 2 and a three-by-two instance of the argument
for Theorem 1, not a general bound on the degree of risk-avoiding truthfulness (RAT).
We omit complete-list insertion, deferred acceptance bounds and the small-side result.

## References

* Yuanhongde Wang (2026), *Constant RAT-Degree Bounds for Stable Matching*, §2,
  independent preprint, [DOI](https://doi.org/10.5281/zenodo.25707190).
  Adapted from the author's partial proofs in `lean/Key.lean` at revision
  `e5ce15edb5f458574fee6a6a942eed7a220f4f36` of the
  [source repository](https://github.com/zianyan233/stable-matching-cycle-rat-bounds).
* Eden Hartman, Erel Segal-Halevi and Biaoshuai Tao (2025), *It's Not All Black and White:
  Degree of Truthfulness for Risk-Avoiding Agents*, ACM EC,
  [extended version](https://arxiv.org/pdf/2502.18805v3), Open Question 8.1, p. 28.
  Their deferred acceptance analysis already uses the truncation pattern (§8).
-/

@[expose] public section

namespace MathEconLibExamples.Matching.CycleTruncation

open MathEconLib.Matching MarriageMarket
open MathEconLibExamples.Matching.UnbalancedMarriage

variable {M W : Type*} [DecidableEq M]

/-- On the cycle `a → b → c → d → a`, let `a` keep only first choice `b` acceptable.
Among alternatives to `a`, only `c` may rank higher for `b`. Likewise only `a` may
rank above `c` for `d`. Man `c` prefers `d` to `b`. No outsider's ranking is needed. -/
theorem firstChoice_of_truncateMan (p : MarriageMarket M W) (a c : M) (b d : W)
    (hac : a ≠ c) (hbd : b ≠ d)
    (ha : ∀ z, z ≠ some b → p.ltM a z (some b))
    (hb : ∀ z, z ≠ some c → z ≠ some a → p.ltW b z (some a))
    (hc : p.ltM c (some b) (some d))
    (hd : ∀ z, z ≠ some a → z ≠ some c → p.ltW d z (some c))
    {μ : M ≃. W} (hs : (p.truncateMan a b).IsStableMatching μ) :
    μ a = some b := by
  by_contra hab
  have single : μ a = none := by
    have hir : (p.truncateMan a b).leM a none (μ a) := hs.1.1 a
    cases h : μ a with
    | none => rfl
    | some w =>
      rw [h, truncateMan_none_le_some] at hir
      let := p.prefM a
      exact False.elim ((not_le_of_gt (ha _ (h ▸ hab : some w ≠ some b))) hir)
  -- Woman b must get c: otherwise a and b block.
  have hbc : μ.symm b = some c := by
    by_contra h
    have hba : μ.symm b ≠ some a := fun e => hab (μ.eq_some_iff.mp e)
    refine hs.2.1 a b ⟨?_, hb _ h hba⟩
    change (p.truncateMan a b).ltM a (μ a) (some b)
    rw [single, truncateMan_none_lt_some]
    let := p.prefM a
    exact le_rfl
  have hcb : μ c = some b := μ.eq_some_iff.mp hbc
  have hda : μ.symm d ≠ some a := by
    intro h
    exact (Option.some_ne_none d) ((μ.eq_some_iff.mp h).symm.trans single)
  have hdc : μ.symm d ≠ some c := by
    intro h
    exact hbd (Option.some.inj (hcb.symm.trans (μ.eq_some_iff.mp h)))
  -- Now d has neither a nor c, so c and d block.
  refine hs.2.1 c d ⟨?_, hd _ hda hdc⟩
  change (p.truncateMan a b).ltM c (μ c) (some d)
  rw [hcb, truncateMan_ltM_of_ne p a c b hac.symm]
  exact hc

-- Compare both outcomes in the true order. The rule can select differently at each profile.
private theorem gain_of_missed_firstChoice (p : MarriageMarket M W)
    (F : ∀ q : MarriageMarket M W, q.StableMatching) (a c : M) (b d : W)
    (hac : a ≠ c) (hbd : b ≠ d)
    (ha : ∀ z, z ≠ some b → p.ltM a z (some b))
    (hb : ∀ z, z ≠ some c → z ≠ some a → p.ltW b z (some a))
    (hc : p.ltM c (some b) (some d))
    (hd : ∀ z, z ≠ some a → z ≠ some c → p.ltW d z (some c))
    (miss : (F p).matching a ≠ some b) :
    p.ltM a ((F p).matching a) ((F (p.truncateMan a b)).matching a) ∧
      ∀ q : MarriageMarket M W, q.prefM a = p.prefM a → q.prefM c = p.prefM c →
        q.prefW b = p.prefW b → q.prefW d = p.prefW d →
        p.leM a ((F q).matching a) ((F (q.truncateMan a b)).matching a) := by
  constructor
  · rw [firstChoice_of_truncateMan p a c b d hac hbd ha hb hc hd (F _).isStable]
    exact ha _ miss
  · intro q ea ec eb ed
    have forced : (F (q.truncateMan a b)).matching a = some b := by
      apply firstChoice_of_truncateMan q a c b d hac hbd _ _ _ _ (F _).isStable
      · unfold ltM
        rw [ea]
        exact ha
      · unfold ltW
        rw [eb]
        exact hb
      · unfold ltM
        rw [ec]
        exact hc
      · unfold ltW
        rw [ed]
        exact hd
    rw [forced]
    let := p.prefM a
    by_cases h : (F q).matching a = some b
    · rw [h]
      exact le_rfl
    · exact le_of_lt (ha _ h)

/-- For every stable rule on three men and two women, one of two specific truncations
is safe for **every** report of man 2 and strictly profitable at the reference profile.
The three other cycle reports and the deviator's true order stay fixed. The second
branch exchanges the sides to truncate woman 0's list below man 1. -/
theorem safe_profitable_truncation
    (F : ∀ p : MarriageMarket (Fin 3) (Fin 2), p.StableMatching) :
    let completion := fun r => { market with prefM := Function.update market.prefM 2 r }
    (market.ltM 0 ((F market).matching 0) ((F (market.truncateMan 0 0)).matching 0) ∧
      ∀ r,
        let q := completion r
        market.leM 0 ((F q).matching 0) ((F (q.truncateMan 0 0)).matching 0)) ∨
    (market.ltW 0 ((F market).matching.symm 0)
        ((F (market.symm.truncateMan 0 1).symm).matching.symm 0) ∧
      ∀ r,
        let q := completion r
        market.leW 0 ((F q).matching.symm 0)
          ((F (q.symm.truncateMan 0 1).symm).matching.symm 0)) := by
  intro completion
  by_cases h : (F market).matching 0 = some 0
  · -- Man 0 got his first choice, so woman 0 missed hers.
    right
    have miss : (F market).matching.symm 0 ≠ some 1 := by
      rw [(F market).matching.eq_some_iff.mpr h]
      decide
    have gain := gain_of_missed_firstChoice market.symm
      (fun q => StableMatching.symmEquiv q.symm (F q.symm)) 0 1 1 0 (by decide) (by decide)
      (by change ∀ z, z ≠ some 1 → womanRank 0 z < womanRank 0 (some 1); decide)
      (by change ∀ z, z ≠ some 1 → z ≠ some 0 → manRank 1 z < manRank 1 (some 0); decide)
      (by change womanRank 1 (some 1) < womanRank 1 (some 0); decide)
      (by change ∀ z, z ≠ some 0 → z ≠ some 1 → manRank 0 z < manRank 0 (some 1); decide)
      miss
    exact ⟨gain.1, fun r => gain.2 (completion r).symm rfl rfl rfl rfl⟩
  · left
    have gain := gain_of_missed_firstChoice market F 0 1 0 1 (by decide) (by decide)
      (by change ∀ z, z ≠ some 0 → manRank 0 z < manRank 0 (some 0); decide)
      (by change ∀ z, z ≠ some 1 → z ≠ some 0 → womanRank 0 z < womanRank 0 (some 0); decide)
      (by change manRank 1 (some 0) < manRank 1 (some 1); decide)
      (by change ∀ z, z ≠ some 0 → z ≠ some 1 → womanRank 1 z < womanRank 1 (some 1); decide)
      h
    exact ⟨gain.1, fun r => gain.2 (completion r) rfl rfl rfl rfl⟩

end MathEconLibExamples.Matching.CycleTruncation
