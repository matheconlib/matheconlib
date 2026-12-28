/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.GameTheory.Strategic.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Max

/-!
# When can a voter safely misreport?

With `2k + 4` voters, fix any `k` other ballots. For a deterministic rule based on pairwise
margins that selects a strict Condorcet winner whenever one exists, no different ballot
weakly dominates truthful reporting. This is not a claim that truth weakly dominates lies.

The two completions below share an intermediate margin matrix. The original Lean check
(`Vote.bridge` in `lean/Key.lean`) assumes the first difference and residual margins.
Here we derive both from permutations and construct the full profiles. This is the
even-electorate argument of Lemma 1 at the largest knowledge size below the bound, not
a formalization of the RAT-degree, the upper bounds, or the nine individual rules.

## References

* Yuanhongde Wang (2026), *Exact RAT-Degrees of Nine Condorcet Voting Rules*,
  independent preprint, §2, Lemma 1. [DOI](https://doi.org/10.5281/zenodo.25707457).
  [Source and Lean checks](https://github.com/zianyan233/exact-rat-degrees-condorcet-voting).
* Eden Hartman, Erel Segal-Halevi and Biaoshuai Tao (2025), *It's Not All Black and White:
  Degree of Truthfulness for Risk-Avoiding Agents*,
  [extended version, v3](https://arxiv.org/pdf/2502.18805v3),
  Open Question 7.2, p. 22.
-/

namespace MathEconLibExamples.GameTheory.CondorcetReporting

open MathEconLib.GameTheory

variable {m k : ℕ}

private abbrev Ballot (n : ℕ) := Equiv.Perm (Fin n)

private def vote (r : Ballot m) (a b : Fin m) : ℤ :=
  if r a < r b then 1 else if r b < r a then -1 else 0

private theorem reverse_vote (r : Ballot m) (a b : Fin m) :
    vote (r.trans Fin.revPerm) a b = -vote r a b := by
  simp only [vote, Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
  split_ifs <;> omega

-- Look at positions, not candidate names. All earlier positions have the same occupants.
private theorem first_difference {t u : Ballot m} (hne : t ≠ u) :
    ∃ a b, t a < t b ∧ u b < u a ∧ t a = u b ∧
      (∀ c, t c < t a → u c = t c) ∧ (∀ c, u c < u b → t c = u c) := by
  let S := Finset.univ.filter fun i => t.symm i ≠ u.symm i
  have hS : S.Nonempty := by
    by_contra h
    apply hne
    suffices t.symm = u.symm from congrArg Equiv.symm this
    apply Equiv.ext
    intro i
    by_contra hi
    exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let i := S.min' hS
  have hd : t.symm i ≠ u.symm i := (Finset.mem_filter.mp (S.min'_mem hS)).2
  have he (j : Fin m) (hj : j < i) : t.symm j = u.symm j := by
    by_contra h
    exact hj.not_ge (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have ht (c : Fin m) (hc : t c < i) : u c = t c := by
    have e := he (t c) hc
    rw [t.symm_apply_apply] at e
    exact u.eq_symm_apply.mp e
  have hu (c : Fin m) (hc : u c < i) : t c = u c := by
    have e := he (u c) hc
    rw [u.symm_apply_apply] at e
    exact t.eq_symm_apply.mp e.symm
  refine ⟨t.symm i, u.symm i, ?_⟩
  rw [t.apply_symm_apply, u.apply_symm_apply]
  refine ⟨?_, ?_, rfl, ht, hu⟩
  · refine lt_of_le_of_ne (le_of_not_gt fun h => ?_) (fun e => hd (t.symm_apply_eq.mpr e))
    exact h.ne ((ht _ h).symm.trans (u.apply_symm_apply i))
  · refine lt_of_le_of_ne (le_of_not_gt fun h => ?_) (fun e => hd (u.symm_apply_eq.mpr e).symm)
    exact h.ne ((hu _ h).symm.trans (t.apply_symm_apply i))

-- Construct a strict ballot with a first and b second by swapping positions.
private theorem top_two {a b : Fin (m + 3)} (hab : a ≠ b) :
    ∃ r : Ballot (m + 3), (∀ c, c ≠ a → r a < r c) ∧
      ∀ c, c ≠ a → c ≠ b → r b < r c := by
  let p := Equiv.swap a 0
  let one : Fin (m + 3) := ⟨1, by omega⟩
  let r := p.trans (Equiv.swap (p b) one)
  have ha : p a = 0 := Equiv.swap_apply_left _ _
  have hra : r a = 0 := by
    rw [show r a = Equiv.swap (p b) one (p a) from rfl, ha]
    exact Equiv.swap_apply_of_ne_of_ne (ha ▸ p.injective.ne hab)
      (fun h => Nat.zero_ne_one (congrArg Fin.val h))
  have hrb : r b = one := Equiv.swap_apply_left _ _
  have ha0 : (r a).val = 0 := congrArg Fin.val hra
  have hb1 : (r b).val = 1 := congrArg Fin.val hrb
  refine ⟨r, ?_, ?_⟩
  · intro c hc
    have := r.injective.ne hc
    omega
  · intro c hca hcb
    have := r.injective.ne hca
    have := r.injective.ne hcb
    omega

-- In a crossed profile, the first difference gives a strict win against the other
-- pivot and cannot reduce the margin of two against any outsider.
private theorem crossed_win {t u p q : Ballot m} {a b : Fin m}
    (ht : t a < t b) (hu : u b < u a) (he : t a = u b)
    (hs : ∀ c, t c < t a → u c = t c)
    (hp : ∀ c, c ≠ a → p a < p c)
    (hq : (∀ c, c ≠ b → q b < q c) ∧ ∀ c, c ≠ b → c ≠ a → q a < q c)
    (c : Fin m) (hc : c ≠ a) :
    0 < vote p a c + vote q a c + vote t a c - vote u a c := by
  by_cases hcb : c = b
  · subst c
    have hba := hq.1 a hc.symm
    simp [vote, hp b hc, hba, hba.not_gt, ht, hu, hu.not_gt]
  · have hmono : vote u a c ≤ vote t a c := by
      have := t.injective.ne hc
      have := hs c
      unfold vote
      split_ifs <;> omega
    have hpa : vote p a c = 1 := ite_eq_left (hp c hc)
    have hqa : vote q a c = 1 := ite_eq_left (hq.2 c hcb hc)
    omega

private abbrev Active (k : ℕ) := Option (Fin k ⊕ Fin 3)

-- The known votes are fixed outside this profile. Cancel each with an unknown vote;
-- the three remaining unknowns submit the two pivot ballots and the reverse of s.
private def row (known : Fin k → Ballot m) (p q r s : Ballot m) : Active k → Ballot m
  | none => r
  | some (.inl i) => (known i).trans Fin.revPerm
  | some (.inr j) => ![p, q, s.trans Fin.revPerm] j

private theorem row_margin (known : Fin k → Ballot m) (p q r s : Ballot m) (a b : Fin m) :
    (∑ i, vote (known i) a b) + (∑ j, vote (row known p q r s j) a b) =
      vote p a b + vote q a b + vote r a b - vote s a b := by
  rw [Fintype.sum_option, Fintype.sum_sum_type, Fin.sum_univ_three]
  change (∑ i, vote (known i) a b) + (vote r a b +
    ((∑ i, vote ((known i).trans Fin.revPerm) a b) +
      (vote p a b + vote q a b + vote (s.trans Fin.revPerm) a b))) = _
  simp only [reverse_vote, Finset.sum_neg_distrib]
  omega

/-- With `k` known and `k + 3` unknown other votes, a report weakly dominates the truth
if and only if it is truthful. Each ballot assigns distinct ranks, best first. The reporting
voter is `none`; the unknown voters are the other active players. Their preferences are arbitrary.
The selector need respect strict Condorcet winners only on feasible profiles. -/
public theorem truthful_le_report_iff
    (known : Fin k → Equiv.Perm (Fin (m + 3)))
    (truth : Option (Fin k ⊕ Fin 3) → Equiv.Perm (Fin (m + 3)))
    (select : (Fin (m + 3) → Fin (m + 3) → ℤ) → Fin (m + 3))
    (report : Equiv.Perm (Fin (m + 3))) :
    let score := fun (r : Equiv.Perm (Fin (m + 3))) (a b : Fin (m + 3)) =>
      if r a < r b then (1 : ℤ) else if r b < r a then -1 else 0
    let margin := fun (v : Option (Fin k ⊕ Fin 3) → Equiv.Perm (Fin (m + 3))) a b =>
      (∑ i, score (known i) a b) + ∑ j, score (v j) a b
    let G : StrategicGame (Option (Fin k ⊕ Fin 3)) (fun _ => Equiv.Perm (Fin (m + 3)))
        (Fin (m + 3))ᵒᵈ := ⟨fun i v => OrderDual.toDual (truth i (select (margin v)))⟩
    (∀ v a, (∀ b, b ≠ a → 0 < margin v a b) → select (margin v) = a) →
      ((show G.Strategy none from truth none) ≤ (show G.Strategy none from report) ↔
        report = truth none) := by
  intro score margin G hselect
  constructor
  · intro hsafe
    by_contra hne
    let t := truth none
    obtain ⟨a, b, ht, hu, he, hs, hs'⟩ := first_difference (Ne.symm hne)
    have hab : a ≠ b := fun h => ht.ne (congrArg t h)
    obtain ⟨p, hp, hp'⟩ := top_two hab
    obtain ⟨q, hq, hq'⟩ := top_two hab.symm
    let v := row known p q
    have D (r s : Ballot (m + 3)) (x y : Fin (m + 3)) :
        margin (v r s) x y = vote p x y + vote q x y + vote r x y - vote s x y :=
      row_margin known p q r s x y
    have ha : select (margin (v t report)) = a := by
      apply hselect
      intro c hc
      rw [D]
      exact crossed_win ht hu he hs hp ⟨hq, hq'⟩ c hc
    have hb : select (margin (v report t)) = b := by
      apply hselect
      intro c hc
      rw [D, add_comm (vote p b c) (vote q b c)]
      exact crossed_win hu ht he.symm hs' hq ⟨hp, hp'⟩ c hc
    -- The last ballot cancels the focal vote in one cell of each row.
    have same : margin (v report report) = margin (v t t) := by
      funext x y
      rw [D, D, add_sub_cancel_right, add_sub_cancel_right]
    have safe (s : Ballot (m + 3)) :
        t (select (margin (v report s))) ≤ t (select (margin (v t s))) := by
      apply StrategicGame.Strategy.le_def.mp hsafe (v t s) (v report s) rfl rfl
      rintro (_ | j) hj
      · exact (hj rfl).elim
      · cases j <;> rfl
    -- Safety on both rows would rank b at least as high as a under the true ballot.
    have h₁ := safe report
    have h₂ := safe t
    rw [ha, same] at h₁
    rw [hb] at h₂
    exact ht.not_ge (h₂.trans h₁)
  · rintro rfl
    exact le_rfl

end MathEconLibExamples.GameTheory.CondorcetReporting
