/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak, Yuanhongde Wang,
Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Yuanhongde Wang,
Ruy Jose Guerra Barretto de Queiroz
-/
module

public import MathEconLib.Mechanism.CyclicMonotonicity
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Interval.Set.Defs
import MathEconLib.ForMathlib.Combinatorics.Quiver.Path.PotentialUniqueness
import Mathlib.Tactic.Linarith

/-!
# Uniqueness of anchored dominant-strategy payments

Fix one agent with own-type values `v` facing a cyclically monotone outcome rule `f`, and an anchor
report `a`. Write `d s t` for the infimum of the weights of the paths from `s` to `t` in the
complete quiver on types, where the arrow `s ⟶ t` stands for true type `t` considering the report
`s` and weighs `misreportLoss v f s t`. Among the payment schedules that make truthful reporting
optimal and charge nothing at `a`, the largest charges `d a t` at each report `t` and the smallest
charges `-d t a`. Every amount between the two is charged at `t` by some such schedule.

The schedule is therefore unique exactly when `d a t + d t a = 0` for every report `t`, and this is
also exactly when any two implementing schedules differ by a constant. With several agents and
private values, the criterion is imposed on every agent's slice, and the constant may depend on the
other agents' reports. No finiteness, countability, continuity or measurability of type spaces is
assumed.

## Main definitions

* `DirectMechanism.Quasilinear.lowerRochet v f a`: for a slice-cyclically monotone rule `f`, the
  mechanism with the pointwise smallest payments among DSIC mechanisms implementing `f` that charge
  each agent zero whenever they report their anchor type, for every fixed profile of opponents'
  reports.

## Main statements

* `DirectMechanism.Quasilinear.isGreatest_payment`, `DirectMechanism.Quasilinear.isLeast_payment`:
  the largest and smallest implementing schedules of one agent that vanish at the anchor.
* `DirectMechanism.Quasilinear.exists_payment_eq_iff`: the amounts that such schedules charge at a
  report.
* `DirectMechanism.Quasilinear.existsUnique_payment_iff`,
  `DirectMechanism.Quasilinear.forall_payment_eq_add_const_iff`: the uniqueness criterion for one
  agent, for anchored schedules and up to an additive constant.
* `DirectMechanism.Quasilinear.isDSIC_lowerRochet`,
  `DirectMechanism.Quasilinear.payment_lowerRochet_le_payment_sub`: the lower Rochet mechanism is
  DSIC, and relative to its payment at the anchor report a DSIC mechanism charges no less.
* `DirectMechanism.Quasilinear.existsUnique_transfer_iff`,
  `DirectMechanism.Quasilinear.forall_transfer_payment_eq_add_const_iff`: the uniqueness criterion
  for DSIC mechanisms under private values.

## References

Birgit Heydenreich, Rudolf Müller, Marc Uetz and Rakesh V. Vohra (2009), *Characterization of
Revenue Equivalence*, *Econometrica* **77**(1), 307–316. Corollary 1 gives the equivalent criterion
on type graphs, stated for all pairs of types instead of a fixed anchor.
[DOI: 10.3982/ECTA7168](https://doi.org/10.3982/ECTA7168).

Jean-Charles Rochet (1987), *A necessary and sufficient condition for rationalizability in a
quasi-linear context*, *Journal of Mathematical Economics* **16**(2), 191–200.
[DOI: 10.1016/0304-4068(87)90007-3](https://doi.org/10.1016/0304-4068(87)90007-3).

## Tags

mechanism design, cyclic monotonicity, dominant-strategy incentive compatibility, payment
uniqueness, revenue equivalence
-/

@[expose] public section

namespace MathEconLib.Mechanism.DirectMechanism.Quasilinear

section OneAgent

variable {T O : Type*} {v : T → O → ℝ} {f : T → O}

/-- Implementing payments are the potentials of the misreport losses on the complete quiver. -/
private theorem truthful_iff_potential (p : T → ℝ) :
    (∀ t s, v t (f s) - p s ≤ v t (f t) - p t) ↔
      ∀ {x y : Quiver.Complete T} (e : x ⟶ y),
        p y.as - p x.as ≤ Quiver.Complete.weight (misreportLoss v f) e :=
  (truthful_iff_sub_le_misreportLoss v f p).trans
    ⟨fun h {x y} _ ↦ h x.as y.as, fun h s t ↦ h (x := ⟨s⟩) (y := ⟨t⟩) ()⟩

/-- For a cyclically monotone rule, the path potential from the anchor is the largest payment
schedule that makes truthful reporting optimal and vanishes at the anchor. It is the largest at
every report simultaneously. -/
theorem isGreatest_payment (h : CyclicallyMonotone v f) (a : T) :
    IsGreatest {p : T → ℝ | (∀ t s, v t (f s) - p s ≤ v t (f t) - p t) ∧ p a = 0}
      fun t ↦ Quiver.pathPotential (Quiver.Complete.weight (misreportLoss v f)) ⟨a⟩ ⟨t⟩ := by
  refine ⟨⟨(truthful_iff_potential _).2 fun {x y} e ↦
    h.pathPotential_sub_le (Quiver.Complete.path y.as [] a) e, h.pathPotential_self ⟨a⟩⟩, ?_⟩
  rintro p ⟨hp, ha⟩ t
  simpa [ha] using Quiver.le_pathPotential ((truthful_iff_potential p).1 hp) (a := ⟨a⟩) (t := ⟨t⟩)

/-- For a cyclically monotone rule, the negative of the path potential back to the anchor is the
smallest payment schedule that makes truthful reporting optimal and vanishes at the anchor. It is
the smallest at every report simultaneously. -/
theorem isLeast_payment (h : CyclicallyMonotone v f) (a : T) :
    IsLeast {p : T → ℝ | (∀ t s, v t (f s) - p s ≤ v t (f t) - p t) ∧ p a = 0}
      fun t ↦ -Quiver.pathPotential (Quiver.Complete.weight (misreportLoss v f)) ⟨t⟩ ⟨a⟩ := by
  refine ⟨⟨(truthful_iff_potential _).2 fun {x y} e ↦
    h.neg_pathPotential_sub_le (Quiver.Complete.path a [] x.as) e, ?_⟩, ?_⟩
  · simpa using h.pathPotential_self ⟨a⟩
  · rintro p ⟨hp, ha⟩ t
    simpa [ha] using
      Quiver.neg_pathPotential_le ((truthful_iff_potential p).1 hp) (a := ⟨a⟩) (t := ⟨t⟩)

/-- For a cyclically monotone rule, some payment schedule that makes truthful reporting optimal
and vanishes at the anchor `a` charges `c` at the report `t` exactly when `c` lies between the
smallest and the largest such charge. -/
theorem exists_payment_eq_iff (h : CyclicallyMonotone v f) (a t : T) (c : ℝ) :
    (∃ p : T → ℝ, (∀ t s, v t (f s) - p s ≤ v t (f t) - p t) ∧ p a = 0 ∧ p t = c) ↔
      c ∈ Set.Icc
        (-Quiver.pathPotential (Quiver.Complete.weight (misreportLoss v f)) ⟨t⟩ ⟨a⟩)
        (Quiver.pathPotential (Quiver.Complete.weight (misreportLoss v f)) ⟨a⟩ ⟨t⟩) := by
  rw [← h.exists_potential_eq_iff Quiver.Complete.isStronglyConnected]
  constructor
  · rintro ⟨p, hp, ha, ht⟩
    exact ⟨fun x ↦ p x.as, (truthful_iff_potential p).1 hp, ha, ht⟩
  · rintro ⟨φ, hφ, ha, ht⟩
    exact ⟨fun x ↦ φ ⟨x⟩, (truthful_iff_potential _).2 hφ, ha, ht⟩

/-- Suppose that for every pair `s, t` in a nonempty set of reports `S`, the floor at `t` is at
most the ceiling at `s` plus the path potential from `s` to `t`.
The greatest truthful payment schedule respecting these intervals is the
pointwise infimum of the Rochet schedules anchored at each ceiling. This also determines the
greatest charges outside `S`, even if no single ceiling attains the infimum. -/
theorem isGreatest_payment_mem_Icc (h : CyclicallyMonotone v f) {S : Set T} (hS : S.Nonempty)
    (lower upper : T → ℝ)
    (hcompat : ∀ s ∈ S, ∀ t ∈ S, lower t - upper s ≤
      Quiver.pathPotential (Quiver.Complete.weight (misreportLoss v f)) ⟨s⟩ ⟨t⟩) :
    IsGreatest {p : T → ℝ | (∀ t s, v t (f s) - p s ≤ v t (f t) - p t) ∧
        ∀ t ∈ S, p t ∈ Set.Icc (lower t) (upper t)}
      fun t ↦ ⨅ s : S, upper s +
        Quiver.pathPotential (Quiver.Complete.weight (misreportLoss v f)) ⟨s⟩ ⟨t⟩ := by
  let q (s : S) (t : T) := upper s +
    Quiver.pathPotential (Quiver.Complete.weight (misreportLoss v f)) ⟨s⟩ ⟨t⟩
  have hq (s : S) (x y : T) : q s y - q s x ≤ misreportLoss v f x y := by
    dsimp only [q]
    rw [add_sub_add_left_eq_sub]
    exact (truthful_iff_sub_le_misreportLoss v f _).1 (isGreatest_payment h s).1.1 x y
  have hfloor (t : T) (ht : t ∈ S) (s : S) : lower t ≤ q s t :=
    sub_le_iff_le_add'.mp (hcompat s s.property t ht)
  -- The IC constraint for type a reporting t bounds the infimum even outside S.
  obtain ⟨a, ha⟩ := hS
  have : Nonempty S := ⟨⟨a, ha⟩⟩
  have hb (t : T) : BddBelow (Set.range fun s : S ↦ q s t) := by
    refine ⟨lower a - misreportLoss v f t a, ?_⟩
    rintro _ ⟨s, rfl⟩
    linarith only [hfloor a ha s, hq s t a]
  have hle (t : T) (s : S) : (⨅ r : S, q r t) ≤ q s t := ciInf_le (hb t) s
  refine ⟨⟨(truthful_iff_sub_le_misreportLoss v f _).2 ?_, ?_⟩, ?_⟩
  · intro x y
    rw [sub_le_comm]
    refine le_ciInf fun s ↦ ?_
    linarith only [hle y s, hq s x y]
  · intro t ht
    refine ⟨le_ciInf (hfloor t ht), (hle t ⟨t, ht⟩).trans_eq ?_⟩
    simp only [q, h.pathPotential_self, add_zero]
  · rintro p ⟨hp, hpS⟩ t
    refine le_ciInf fun s ↦ ?_
    have hd := Quiver.le_pathPotential ((truthful_iff_potential p).1 hp) (a := ⟨s⟩) (t := ⟨t⟩)
    exact (sub_le_iff_le_add'.mp hd).trans (add_le_add_left (hpS s s.property).2 _)

/-- A cyclically monotone rule admits truthful payments within prescribed intervals on `S`
exactly when every floor minus every ceiling is bounded by the corresponding path potential.
Paths may pass through reports outside `S`. Equal floors and ceilings test whether a partial
payment schedule extends to all reports. -/
theorem exists_payment_mem_Icc_iff (h : CyclicallyMonotone v f) (S : Set T)
    (lower upper : T → ℝ) :
    (∃ p : T → ℝ, (∀ t s, v t (f s) - p s ≤ v t (f t) - p t) ∧
      ∀ t ∈ S, p t ∈ Set.Icc (lower t) (upper t)) ↔
    ∀ s ∈ S, ∀ t ∈ S, lower t - upper s ≤
      Quiver.pathPotential (Quiver.Complete.weight (misreportLoss v f)) ⟨s⟩ ⟨t⟩ := by
  constructor
  · rintro ⟨p, hp, hpS⟩ s hs t ht
    exact (sub_le_sub (hpS t ht).1 (hpS s hs).2).trans
      (Quiver.le_pathPotential ((truthful_iff_potential p).1 hp) (a := ⟨s⟩) (t := ⟨t⟩))
  · intro hcompat
    rcases S.eq_empty_or_nonempty with rfl | hS
    · obtain ⟨p, hp⟩ := (exists_payment_iff_cyclicallyMonotone v f).2 h
      exact ⟨p, hp, by simp⟩
    · exact ⟨_, (isGreatest_payment_mem_Icc h hS lower upper hcompat).1⟩

/-- The dual lower envelope gives the least truthful charges on *all* reports.
The constrained menu need not be finite and the supremum need not be attained. -/
theorem isLeast_payment_mem_Icc (h : CyclicallyMonotone v f) {S : Set T} (hS : S.Nonempty)
    (lower upper : T → ℝ)
    (hcompat : ∀ s ∈ S, ∀ t ∈ S, lower t - upper s ≤
      Quiver.pathPotential (Quiver.Complete.weight (misreportLoss v f)) ⟨s⟩ ⟨t⟩) :
    IsLeast {p : T → ℝ | (∀ t s, v t (f s) - p s ≤ v t (f t) - p t) ∧
        ∀ t ∈ S, p t ∈ Set.Icc (lower t) (upper t)}
      fun t ↦ ⨆ s : S, lower s -
        Quiver.pathPotential (Quiver.Complete.weight (misreportLoss v f)) ⟨t⟩ ⟨s⟩ := by
  let q (s : S) (t : T) := lower s -
    Quiver.pathPotential (Quiver.Complete.weight (misreportLoss v f)) ⟨t⟩ ⟨s⟩
  have hq (s : S) (x y : T) : q s y - q s x ≤ misreportLoss v f x y := by
    have hi := (truthful_iff_sub_le_misreportLoss v f _).1 (isLeast_payment h s).1.1 x y
    dsimp only [q]
    linarith only [hi]
  have bound (p : T → ℝ) (hp : ∀ t s, v t (f s) - p s ≤ v t (f t) - p t)
      (hpS : ∀ t ∈ S, p t ∈ Set.Icc (lower t) (upper t)) (t : T) (s : S) :
      q s t ≤ p t := by
    have hd := Quiver.le_pathPotential ((truthful_iff_potential p).1 hp) (a := ⟨t⟩) (t := ⟨s⟩)
    exact sub_le_comm.mp ((sub_le_sub_right (hpS s s.property).1 _).trans hd)
  obtain ⟨p, hp, hpS⟩ := (exists_payment_mem_Icc_iff h S lower upper).2 hcompat
  have : Nonempty S := hS.to_subtype
  have hb (t : T) : BddAbove (Set.range fun s : S ↦ q s t) := by
    refine ⟨p t, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact bound p hp hpS t s
  have hle (t : T) (s : S) : q s t ≤ ⨆ r : S, q r t := le_ciSup (hb t) s
  refine ⟨⟨(truthful_iff_sub_le_misreportLoss v f _).2 ?_, ?_⟩, ?_⟩
  · intro x y
    rw [sub_le_iff_le_add]
    refine ciSup_le fun s ↦ ?_
    exact (sub_le_iff_le_add.mp (hq s x y)).trans (add_le_add_right (hle x s) _)
  · intro t ht
    refine ⟨?_, (ciSup_le (bound p hp hpS t)).trans (hpS t ht).2⟩
    simpa only [q, h.pathPotential_self, sub_zero] using hle t ⟨t, ht⟩
  · rintro r ⟨hr, hrS⟩ t
    exact ciSup_le (bound r hr hrS t)

/-- Worst positive shortfall over ordered pairs. Only the observations are finite;
the path potential still uses the whole report space. -/
noncomputable def paymentViolation (v : T → O → ℝ) (f : T → O)
    {S : Finset T} (hS : S.Nonempty) (lower upper : T → ℝ) : ℝ :=
  max 0 ((S ×ˢ S).sup' (hS.product hS) fun st ↦ lower st.2 - upper st.1 -
    Quiver.pathPotential (Quiver.Complete.weight (misreportLoss v f)) ⟨st.1⟩ ⟨st.2⟩)

section Relaxation

variable {S : Finset T} (hS : S.Nonempty) (lower upper : T → ℝ)

/-- One ordered pair witnesses every insufficient nonnegative total widening. -/
theorem exists_paymentViolation_pair :
    ∃ s ∈ S, ∃ t ∈ S, paymentViolation v f hS lower upper =
      max 0 (lower t - upper s -
        Quiver.pathPotential (Quiver.Complete.weight (misreportLoss v f)) ⟨s⟩ ⟨t⟩) := by
  obtain ⟨⟨s, t⟩, hst, he⟩ := Finset.exists_mem_eq_sup' (hS.product hS) fun st ↦
    lower st.2 - upper st.1 -
      Quiver.pathPotential (Quiver.Complete.weight (misreportLoss v f)) ⟨st.1⟩ ⟨st.2⟩
  exact ⟨s, (Finset.mem_product.mp hst).1, t, (Finset.mem_product.mp hst).2, congrArg (max 0) he⟩

/-- Only the total widening matters. In particular, moving just one endpoint costs
the full violation, whether it is the floor or the ceiling. -/
theorem exists_payment_relaxed_iff (h : CyclicallyMonotone v f)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∃ p : T → ℝ, (∀ t s, v t (f s) - p s ≤ v t (f t) - p t) ∧
      ∀ t ∈ S, p t ∈ Set.Icc (lower t - a) (upper t + b)) ↔
      paymentViolation v f hS lower upper ≤ a + b := by
  refine (exists_payment_mem_Icc_iff h (S : Set T) (fun t ↦ lower t - a)
    (fun t ↦ upper t + b)).trans ?_
  rw [paymentViolation, max_le_iff, and_iff_right (add_nonneg ha hb), Finset.sup'_le_iff]
  constructor
  · rintro hc ⟨s, t⟩ hst
    obtain ⟨hs, ht⟩ := Finset.mem_product.mp hst
    dsimp only
    linarith only [hc s hs t ht]
  · intro hc s hs t ht
    have hst := hc (s, t) (Finset.mem_product.mpr ⟨hs, ht⟩)
    dsimp only at hst
    linarith only [hst]

/-- The sharp symmetric relaxation is attained, including when the data already fit. -/
theorem isLeast_symmetric_payment_relaxation (h : CyclicallyMonotone v f) :
    IsLeast {δ : ℝ | 0 ≤ δ ∧ ∃ p : T → ℝ,
        (∀ t s, v t (f s) - p s ≤ v t (f t) - p t) ∧
        ∀ t ∈ S, p t ∈ Set.Icc (lower t - δ) (upper t + δ)}
      (paymentViolation v f hS lower upper / 2) := by
  have hδ : 0 ≤ paymentViolation v f hS lower upper / 2 :=
    div_nonneg (le_max_left _ _) (by norm_num)
  refine ⟨⟨hδ, (exists_payment_relaxed_iff hS lower upper h hδ hδ).2 (by linarith)⟩, ?_⟩
  rintro δ ⟨hd, hp⟩
  linarith only [(exists_payment_relaxed_iff hS lower upper h hd hd).1 hp]

end Relaxation

/-- **Uniqueness of anchored payments** for one agent. For a cyclically monotone rule, exactly one
payment schedule makes truthful reporting optimal and vanishes at the anchor `a` if and only if the
path potentials from `a` to each report and back sum to zero. -/
theorem existsUnique_payment_iff (h : CyclicallyMonotone v f) (a : T) :
    (∃! p : T → ℝ, (∀ t s, v t (f s) - p s ≤ v t (f t) - p t) ∧ p a = 0) ↔
      ∀ t, Quiver.pathPotential (Quiver.Complete.weight (misreportLoss v f)) ⟨a⟩ ⟨t⟩ +
        Quiver.pathPotential (Quiver.Complete.weight (misreportLoss v f)) ⟨t⟩ ⟨a⟩ = 0 := by
  have hu := isGreatest_payment h a
  have hl := isLeast_payment h a
  constructor
  · intro H t
    have := congrFun (H.unique hu.1 hl.1) t
    simp only at this
    linarith
  · intro H
    refine ⟨_, hu.1, fun p hp ↦ le_antisymm (hu.2 hp) fun t ↦ ?_⟩
    have := hl.2 hp t
    simp only at this ⊢
    linarith [H t]

/-- For a cyclically monotone rule, any two payment schedules that make truthful reporting optimal
differ by a constant exactly when the path potentials from the anchor `a` to each report and back
sum to zero. The left side does not mention `a`, so the criterion holds at every anchor or at
none. -/
theorem forall_payment_eq_add_const_iff (h : CyclicallyMonotone v f) (a : T) :
    (∀ p q : T → ℝ, (∀ t s, v t (f s) - p s ≤ v t (f t) - p t) →
        (∀ t s, v t (f s) - q s ≤ v t (f t) - q t) → ∃ c, ∀ t, p t = q t + c) ↔
      ∀ t, Quiver.pathPotential (Quiver.Complete.weight (misreportLoss v f)) ⟨a⟩ ⟨t⟩ +
        Quiver.pathPotential (Quiver.Complete.weight (misreportLoss v f)) ⟨t⟩ ⟨a⟩ = 0 := by
  have key := h.forall_potential_eq_add_const_iff Quiver.Complete.isStronglyConnected ⟨a⟩
  constructor
  · intro H t
    refine key.1 (fun φ ψ hφ hψ ↦ ?_) ⟨t⟩
    obtain ⟨c, hc⟩ := H (fun x ↦ φ ⟨x⟩) (fun x ↦ ψ ⟨x⟩) ((truthful_iff_potential _).2 hφ)
      ((truthful_iff_potential _).2 hψ)
    exact ⟨c, fun x ↦ hc x.as⟩
  · intro H p q hp hq
    obtain ⟨c, hc⟩ := key.2 (fun x ↦ H x.as) _ _ ((truthful_iff_potential p).1 hp)
      ((truthful_iff_potential q).1 hq)
    exact ⟨c, fun t ↦ hc ⟨t⟩⟩

end OneAgent

section Multiagent

variable {I : Type*} {T : I → Type*} {O : Type*} [DecidableEq I]
  {v : (i : I) → T i → O → ℝ} {f : Profile T → O}

/-- For a slice-cyclically monotone rule `f`, `lowerRochet v f a` gives the pointwise smallest
payments among DSIC mechanisms implementing `f` that charge each agent zero whenever they report
their anchor type, for every fixed profile of opponents' reports. Since `payment = -transfer`, these
are the greatest net transfers.

On each slice, agent `i` pays the negative of the path potential of the misreport losses from its
report back to its anchor report `a i`. See `isDSIC_lowerRochet`,
`payment_lowerRochet_update_anchor` and `payment_lowerRochet_le_payment_sub`. -/
noncomputable def lowerRochet (v : (i : I) → T i → O → ℝ) (f : Profile T → O) (a : Profile T) :
    DirectMechanism I T O where
  outcome := f
  transfer i r := Quiver.pathPotential
    (Quiver.Complete.weight (misreportLoss (v i) fun t ↦ f (Function.update r i t))) ⟨r i⟩ ⟨a i⟩

@[simp] theorem outcome_lowerRochet (v : (i : I) → T i → O → ℝ) (f : Profile T → O)
    (a : Profile T) : (lowerRochet v f a).outcome = f := rfl

theorem payment_lowerRochet (v : (i : I) → T i → O → ℝ) (f : Profile T → O) (a : Profile T)
    (i : I) (r : Profile T) :
    (lowerRochet v f a).payment i r = -Quiver.pathPotential
      (Quiver.Complete.weight (misreportLoss (v i) fun t ↦ f (Function.update r i t))) ⟨r i⟩
        ⟨a i⟩ := rfl

/-- Changing an agent's own report does not change that agent's lower Rochet payment schedule. -/
theorem payment_lowerRochet_update (v : (i : I) → T i → O → ℝ) (f : Profile T → O)
    (a : Profile T) (i : I) (r : Profile T) (t : T i) :
    (lowerRochet v f a).payment i (Function.update r i t) = -Quiver.pathPotential
      (Quiver.Complete.weight (misreportLoss (v i) fun t ↦ f (Function.update r i t))) ⟨t⟩
        ⟨a i⟩ := by
  rw [payment_lowerRochet]
  simp only [Function.update_idem, Function.update_self]

/-- Lower Rochet transfers make every slice-cyclically monotone rule DSIC. -/
theorem isDSIC_lowerRochet (h : SliceCyclicallyMonotone v f) (a : Profile T) :
    IsDSIC (.ofPrivate v) (lowerRochet v f a) := by
  rw [isDSIC_ofPrivate_iff]
  intro i r t
  have := (isLeast_payment (h i r) (a i)).1.1 t (r i)
  rw [payment_lowerRochet_update, payment_lowerRochet, outcome_lowerRochet]
  simpa only [Function.update_eq_self] using this

/-- Lower Rochet payments vanish when an agent reports its anchor type. -/
theorem payment_lowerRochet_update_anchor (h : SliceCyclicallyMonotone v f) (a r : Profile T)
    (i : I) : (lowerRochet v f a).payment i (Function.update r i (a i)) = 0 := by
  rw [payment_lowerRochet_update]
  exact (isLeast_payment (h i r) (a i)).1.2

/-- Relative to its payment at the anchor report, a DSIC mechanism charges an agent no less than
the lower Rochet payment for its own outcome rule. -/
theorem payment_lowerRochet_le_payment_sub {M : DirectMechanism I T O}
    (hM : IsDSIC (.ofPrivate v) M) (a : Profile T) (i : I) (r : Profile T) :
    (lowerRochet v M.outcome a).payment i r ≤
      M.payment i r - M.payment i (Function.update r i (a i)) := by
  have := Quiver.neg_pathPotential_le ((truthful_iff_potential _).1 (hM.slice i r))
    (a := ⟨a i⟩) (t := ⟨r i⟩)
  rw [payment_lowerRochet]
  simpa only [Function.update_eq_self] using this

/-- For a slice-cyclically monotone rule under private values, the payments of any two DSIC
mechanisms with outcome rule `f` differ, on each agent's slice, by a constant independent of that
agent's report if and only if on every slice the path potentials from the anchor to each report and
back sum to zero. The constant may depend on the agent and on the other agents' reports. -/
theorem forall_transfer_payment_eq_add_const_iff (h : SliceCyclicallyMonotone v f)
    (a : Profile T) :
    (∀ τ τ' : (i : I) → Profile T → ℝ, IsDSIC (.ofPrivate v) ⟨f, τ⟩ →
        IsDSIC (.ofPrivate v) ⟨f, τ'⟩ → ∀ i (r : Profile T), ∃ c, ∀ t,
          Mechanism.payment ⟨f, τ⟩ i (Function.update r i t) =
            Mechanism.payment ⟨f, τ'⟩ i (Function.update r i t) + c) ↔
      ∀ i (r : Profile T) (t : T i),
        Quiver.pathPotential (Quiver.Complete.weight
          (misreportLoss (v i) fun s ↦ f (Function.update r i s))) ⟨a i⟩ ⟨t⟩ +
        Quiver.pathPotential (Quiver.Complete.weight
          (misreportLoss (v i) fun s ↦ f (Function.update r i s))) ⟨t⟩ ⟨a i⟩ = 0 := by
  constructor
  · intro H i r t
    obtain ⟨c, hc⟩ := H _ _ (isDSIC_rochet h a) (isDSIC_lowerRochet h a) i r
    change ∀ s, (rochet v f a).payment i (Function.update r i s) =
      (lowerRochet v f a).payment i (Function.update r i s) + c at hc
    have ha := hc (a i)
    rw [payment_rochet_update_anchor h, payment_lowerRochet_update_anchor h, zero_add] at ha
    have ht := hc t
    rw [← ha, add_zero, payment_rochet_update, payment_lowerRochet_update] at ht
    simp only [ht, neg_add_cancel]
  · intro H τ τ' hτ hτ' i r
    exact (forall_payment_eq_add_const_iff (h i r) (a i)).2 (H i r) _ _ (hτ.slice i r)
      (hτ'.slice i r)

/-- **Uniqueness of anchored DSIC payments.** For a slice-cyclically monotone rule under private
values, exactly one family of transfers makes `f` DSIC with zero payment whenever an agent reports
its anchor type if and only if on every agent's slice the path potentials from the anchor to each
report and back sum to zero. -/
theorem existsUnique_transfer_iff (h : SliceCyclicallyMonotone v f) (a : Profile T) :
    (∃! τ : (i : I) → Profile T → ℝ, IsDSIC (.ofPrivate v) ⟨f, τ⟩ ∧
        ∀ i (r : Profile T), Mechanism.payment ⟨f, τ⟩ i (Function.update r i (a i)) = 0) ↔
      ∀ i (r : Profile T) (t : T i),
        Quiver.pathPotential (Quiver.Complete.weight
          (misreportLoss (v i) fun s ↦ f (Function.update r i s))) ⟨a i⟩ ⟨t⟩ +
        Quiver.pathPotential (Quiver.Complete.weight
          (misreportLoss (v i) fun s ↦ f (Function.update r i s))) ⟨t⟩ ⟨a i⟩ = 0 := by
  have hu : IsDSIC (.ofPrivate v) ⟨f, (rochet v f a).transfer⟩ ∧ ∀ i (r : Profile T),
      Mechanism.payment ⟨f, (rochet v f a).transfer⟩ i (Function.update r i (a i)) = 0 :=
    ⟨isDSIC_rochet h a, fun i r ↦ payment_rochet_update_anchor h a r i⟩
  constructor
  · intro H i r t
    have heq := congrFun (congrFun (H.unique hu (y₂ := (lowerRochet v f a).transfer)
      ⟨isDSIC_lowerRochet h a, fun i r ↦ payment_lowerRochet_update_anchor h a r i⟩) i)
      (Function.update r i t)
    have h₁ := payment_rochet_update v f a i r t
    have h₂ := payment_lowerRochet_update v f a i r t
    rw [Mechanism.payment_eq_neg_transfer] at h₁ h₂
    linarith
  · intro H
    refine ⟨_, hu, fun τ ⟨hτ, h₀⟩ ↦ funext fun i ↦ funext fun r ↦ ?_⟩
    obtain ⟨c, hc⟩ := (forall_transfer_payment_eq_add_const_iff h a).2 H _ _ hτ hu.1 i r
    have ha := hc (a i)
    have hr := hc (r i)
    rw [h₀, hu.2] at ha
    rw [Function.update_eq_self, Mechanism.payment_eq_neg_transfer,
      Mechanism.payment_eq_neg_transfer] at hr
    linarith

end Multiagent

end MathEconLib.Mechanism.DirectMechanism.Quasilinear

end
