/-
Copyright (c) 2026 Jingyuan Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingyuan Li
-/
module

public import MathEconLib.ForMathlib.MeasureTheory.AnalyticUniformization

/-!
# Measurable selections from closed relations

Two selection results for Borel relations:

* `MeasureTheory.exists_measurable_selection_of_closed_family`: a measurable choice function
  through a countable family of closed relations with nonempty sections. The relation is allowed
  to vary with a measurable parameter `z`, and the selection works everywhere.
* `MeasureTheory.measurableSet_of_unique_borel_selection`: a selection of a Borel relation that
  is unique on a Borel set is Borel measurable there.

The first proof approximates a selection by a dense sequence in a proper metric space and passes
to a limit. The second uses analyticity of the graph and its complement, together with Suslin's
theorem.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology

namespace MeasureTheory

section ClosedFamily

variable {X Y E : Type*} [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] [MetricSpace E] [ProperSpace E] [Nonempty E] [MeasurableSpace E]
  [BorelSpace E]

/-- A measurable selection through a countable family of closed relations. The parameter `z` may
vary measurably, and the selected relation is allowed to depend on `x`. -/
theorem exists_measurable_selection_of_closed_family (z : X → Y) (hz : Measurable z)
    (S : ℕ → Set (Y × E)) (hs : ∀ n, IsClosed (S n))
    (ex : ∀ x, ∃ n y, (z x, y) ∈ S n) :
    ∃ f : X → E, Measurable f ∧ ∀ x, ∃ n, (z x, f x) ∈ S n := by
  classical
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq E
  let r (n : ℕ) := (1 / 2 : ℝ) ^ n
  have pos n : 0 < r n := by unfold r; positivity
  let hit (x : X) (n k i : ℕ) := ∃ y, (z x, y) ∈ S n ∧ dist y (q i) ≤ r k
  have mh n k i : MeasurableSet {x | hit x n k i} := by
    let K := Metric.closedBall (q i) (r k)
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall ..)
    let g (p : Y × K) := (p.1, p.2.val)
    have h := isClosedMap_fst_of_compactSpace _ ((hs n).preimage
      (show Continuous g from continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
    convert hz h.measurableSet using 1
    ext x
    exact ⟨fun ⟨y, hy, hd⟩ => ⟨(z x, ⟨y, hd⟩), hy, rfl⟩, by
      rintro ⟨⟨u, y⟩, hy, e⟩
      change u = z x at e
      subst u
      exact ⟨_, hy, y.property⟩⟩
  have good x : ∃ n, ∃ i, hit x n 0 i := by
    obtain ⟨n, y, hy⟩ := ex x
    obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp hq y _ (pos 0)
    exact ⟨n, i, y, hy, hi.le⟩
  let N x := Nat.find (good x)
  have mn : Measurable N := measurable_find good fun n => by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion (mh n 0)
  have mh' k i : MeasurableSet {x | hit x (N x) k i} := by
    rw [show {x | hit x (N x) k i} = ⋃ n, {x | N x = n} ∩ {x | hit x n k i} by
      ext x
      simp]
    exact MeasurableSet.iUnion fun n => (measurableSet_eq_fun mn measurable_const).inter (mh n k i)
  let Approx (k : ℕ) := {f : X → ℕ // Measurable f ∧ ∀ x, hit x (N x) k (f x)}
  have step k (f : Approx k) : ∃ g : Approx (k + 1),
      ∀ x, dist (q (f.val x)) (q (g.val x)) ≤ 2 * r k := by
    have next x : ∃ i, hit x (N x) (k + 1) i ∧ dist (q (f.val x)) (q i) ≤ 2 * r k := by
      obtain ⟨y, hy, hd⟩ := f.property.2 x
      obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp hq y _ (pos (k + 1))
      refine ⟨i, ⟨y, hy, hi.le⟩, (dist_triangle _ y _).trans ?_⟩
      rw [dist_comm _ y]
      unfold r at *
      rw [pow_succ] at hi
      linarith [pos k]
    refine ⟨⟨fun x => Nat.find (next x), measurable_find next (fun i =>
      (mh' (k + 1) i).inter (f.property.1
        (show MeasurableSet {j | dist (q j) (q i) ≤ 2 * r k} from
          MeasurableSet.of_discrete))), fun x => (Nat.find_spec (next x)).1⟩,
      fun x => (Nat.find_spec (next x)).2⟩
  let f : ∀ k, Approx k := Nat.rec
    (motive := Approx) ⟨fun x => Nat.find (Nat.find_spec (good x)),
      measurable_find (fun x => Nat.find_spec (good x)) (mh' 0),
      fun x => Nat.find_spec (Nat.find_spec (good x))⟩ (fun k g => (step k g).choose)
  let u k x := q ((f k).val x)
  have cu x : CauchySeq (fun n => u n x) := cauchySeq_of_le_geometric (1 / 2) 2
    (by norm_num) fun n => (step n (f n)).choose_spec x
  choose l hl using fun x => cauchySeq_tendsto_of_complete (cu x)
  refine ⟨l, measurable_of_tendsto_metrizable' atTop (f := u)
    (fun n => (measurable_of_countable q).comp (f n).property.1)
    (tendsto_pi_nhds.mpr hl), fun x => ⟨N x, ?_⟩⟩
  choose y hy hd using fun k => (f k).property.2 x
  have lt : Tendsto y atTop (𝓝 (l x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hr : Tendsto r atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have a := hr.add (tendsto_iff_dist_tendsto_zero.mp (hl x))
    rw [zero_add] at a
    exact squeeze_zero (fun _ => dist_nonneg) (fun k => (dist_triangle _ (u k x) _).trans
      (add_le_add_left (hd k) _)) a
  exact (hs _).mem_of_tendsto (tendsto_const_nhds.prodMk_nhds lt) (Eventually.of_forall hy)

end ClosedFamily

section UniqueBorel

variable {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
  [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

private theorem analytic_proj {S : Set (X × Y)} (hS : MeasurableSet S) :
    AnalyticSet (Prod.fst '' S) :=
  hS.analyticSet.image_of_continuous continuous_fst

/-- A selection of a Borel relation that is the only one on a Borel set `E` is Borel on `E`. -/
theorem measurableSet_of_unique_borel_selection {R : Set (X × Y)} (hR : MeasurableSet R)
    {E : Set X} (hE : MeasurableSet E)
    {f : X → Y} (hf : ∀ x ∈ E, (x, f x) ∈ R) (hu : ∀ x ∈ E, ∀ y, (x, y) ∈ R → y = f x)
    {U : Set Y} (hU : MeasurableSet U) : MeasurableSet {x | x ∈ E ∧ f x ∈ U} := by
  have hΓ : MeasurableSet (R ∩ E ×ˢ (univ : Set Y)) := hR.inter (hE.prod MeasurableSet.univ)
  have e1 : {x | x ∈ E ∧ f x ∈ U} =
      Prod.fst '' (R ∩ E ×ˢ (univ : Set Y) ∩ univ ×ˢ U) := by
    ext x
    constructor
    · rintro ⟨hx, hfx⟩
      exact ⟨(x, f x), ⟨⟨hf x hx, hx, trivial⟩, trivial, hfx⟩, rfl⟩
    · rintro ⟨⟨x', y⟩, ⟨⟨hr, hx, -⟩, -, hy⟩, rfl⟩
      exact ⟨hx, hu x' hx y hr ▸ hy⟩
  have e2 : {x | x ∈ E ∧ f x ∈ U}ᶜ = Prod.fst '' (Eᶜ ×ˢ (univ : Set Y)) ∪
      Prod.fst '' (R ∩ E ×ˢ (univ : Set Y) ∩ univ ×ˢ Uᶜ) := by
    ext x
    constructor
    · intro h
      by_cases hx : x ∈ E
      · exact .inr ⟨(x, f x), ⟨⟨hf x hx, hx, trivial⟩, trivial, fun hy => h ⟨hx, hy⟩⟩, rfl⟩
      · exact .inl ⟨(x, f x), ⟨hx, trivial⟩, rfl⟩
    · rintro (⟨⟨x', y⟩, ⟨hx, -⟩, rfl⟩ | ⟨⟨x', y⟩, ⟨⟨hr, hx, -⟩, -, hy⟩, rfl⟩) ⟨hx', hfx⟩
      · exact hx hx'
      · exact hy (hu x' hx y hr ▸ hfx)
  have a1 : AnalyticSet {x | x ∈ E ∧ f x ∈ U} := by
    rw [e1]
    exact analytic_proj (hΓ.inter (MeasurableSet.univ.prod hU))
  have a2 : AnalyticSet {x | x ∈ E ∧ f x ∈ U}ᶜ := by
    rw [e2, union_eq_iUnion]
    exact AnalyticSet.iUnion fun b => by
      cases b
      · exact analytic_proj (hΓ.inter (MeasurableSet.univ.prod hU.compl))
      · exact analytic_proj (hE.compl.prod MeasurableSet.univ)
  exact a1.measurableSet_of_compl a2

end UniqueBorel

end MeasureTheory
