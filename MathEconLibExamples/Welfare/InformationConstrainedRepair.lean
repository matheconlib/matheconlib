/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ForMathlib.Combinatorics.Quiver.Path.Potential
public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Information-constrained income-floor and benefit-cliff repair

One transfer is paid per observable group. All household comparisons, including ties and
zero-weight households, constrain feasibility. The path-potential theorem by Arthur Freitas
Ramos, David Barros Hulak and Ruy Jose Guerra Barretto de Queiroz supplies the cycle
certificate; this file instantiates it rather than rebuilding difference-constraint theory.
A cap is an auxiliary certificate, not a policy assumption in the final least-payment result:
pointwise minima preserve feasibility, so the extremal capped solution is globally least.
-/

public section

namespace MathEconLib.Probability.FinDist.Examples.InformationRepair

variable {I G : Type*} (label : I → G) (earn net : I → ℝ) (line rate : ℝ)

/-- A nonnegative group payment guarantees the income floor and each required earnings gain. -/
def Feasible (pay : G → ℝ) : Prop :=
  (∀ g, 0 ≤ pay g) ∧ (∀ i, line ≤ net i + pay (label i)) ∧
    ∀ i j, earn i ≤ earn j →
      net i + pay (label i) + rate * (earn j - earn i) ≤ net j + pay (label j)

/-- The administrative label graph includes a fixed zero-payment anchor. -/
inductive Vertex {I G : Type*} (label : I → G) (earn : I → ℝ) where
  | anchor
  | group (g : G)

/-- Each arrow encodes an upper difference bound for the negative payment potential. -/
inductive Edge {I G : Type*} (label : I → G) (earn : I → ℝ) :
    Vertex label earn → Vertex label earn → Type _ where
  | lower (g : G) : Edge label earn .anchor (.group g)
  | floor (i : I) : Edge label earn .anchor (.group (label i))
  | cap (g : G) : Edge label earn (.group g) .anchor
  | compare (i j : I) (h : earn i ≤ earn j) :
      Edge label earn (.group (label i)) (.group (label j))

instance : Quiver (Vertex label earn) := ⟨Edge label earn⟩

/-- The lower and cap arrows connect every vertex to the anchor in both directions. -/
instance (a b : Vertex label earn) : Nonempty (Quiver.Path a b) := by
  cases a with
  | anchor =>
    cases b with
    | anchor => exact ⟨.nil⟩
    | group g => exact ⟨.cons .nil (Edge.lower (label := label) (earn := earn) g)⟩
  | group g =>
    cases b with
    | anchor => exact ⟨.cons .nil (Edge.cap (label := label) (earn := earn) g)⟩
    | group h =>
      exact ⟨.cons (.cons .nil (Edge.cap (label := label) (earn := earn) g))
        (Edge.lower (label := label) (earn := earn) h)⟩

/-- Weights with the sign convention of the library's shortest-path potential. -/
def edgeWeight (cap : G → ℝ) {a b : Vertex label earn} (e : a ⟶ b) : ℝ :=
  match e with
  | Edge.lower _ => 0
  | Edge.floor i => net i - line
  | Edge.cap g => cap g
  | Edge.compare i j _ => net j - net i - rate * (earn j - earn i)

/-- A payment is represented as a negative potential, normalized at the anchor. -/
def paymentPotential (pay : G → ℝ) : Vertex label earn → ℝ
  | .anchor => 0
  | .group g => -pay g

theorem paymentPotential_valid {pay cap : G → ℝ}
    (hp : Feasible label earn net line rate pay) (hc : pay ≤ cap) :
    ∀ {a b : Vertex label earn} (e : a ⟶ b),
      paymentPotential label earn pay b - paymentPotential label earn pay a ≤
        edgeWeight label earn net line rate cap e := by
  intro a b e
  cases e with
  | lower g =>
    simp only [paymentPotential,edgeWeight]
    linarith only [hp.1 g]
  | floor i =>
    simp only [paymentPotential,edgeWeight]
    linarith only [hp.2.1 i]
  | cap g =>
    simp only [paymentPotential,edgeWeight]
    linarith only [hc g]
  | compare i j h =>
    simp only [paymentPotential,edgeWeight]
    linarith only [hp.2.2 i j h]

/-- The exact path-potential payment on a graph with an auxiliary cap certificate. -/
noncomputable def pathPayment (cap : G → ℝ) (g : G) : ℝ :=
  -Quiver.pathPotential (edgeWeight label earn net line rate cap)
    Vertex.anchor (Vertex.group g)

theorem pathPayment_feasible {cap : G → ℝ}
    (h : Quiver.HasNoNegativeCycle (edgeWeight label earn net line rate cap)) :
    Feasible label earn net line rate (pathPayment label earn net line rate cap) ∧
      pathPayment label earn net line rate cap ≤ cap := by
  let w : ∀ {a b : Vertex label earn}, (a ⟶ b) → ℝ := edgeWeight label earn net line rate cap
  have hz := h.pathPotential_self (Vertex.anchor : Vertex label earn)
  have he {a b : Vertex label earn} (e : a ⟶ b) :
      Quiver.pathPotential w Vertex.anchor b - Quiver.pathPotential w Vertex.anchor a ≤ w e :=
    h.pathPotential_sub_le (inferInstance : Nonempty
      (Quiver.Path b (Vertex.anchor : Vertex label earn))).some e
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro g
    have hh := he (Edge.lower (label := label) (earn := earn) g)
    change Quiver.pathPotential w Vertex.anchor (Vertex.group g) -
      Quiver.pathPotential w Vertex.anchor Vertex.anchor ≤ 0 at hh
    unfold pathPayment
    change 0 ≤ -Quiver.pathPotential w Vertex.anchor (Vertex.group g)
    linarith only [hh,hz]
  · intro i
    have hh := he (Edge.floor (label := label) (earn := earn) i)
    change Quiver.pathPotential w Vertex.anchor (Vertex.group (label i)) -
      Quiver.pathPotential w Vertex.anchor Vertex.anchor ≤ net i-line at hh
    change line ≤ net i - Quiver.pathPotential w Vertex.anchor (Vertex.group (label i))
    linarith only [hh,hz]
  · intro i j hij
    have hh := he (Edge.compare (label := label) (earn := earn) i j hij)
    change Quiver.pathPotential w Vertex.anchor (Vertex.group (label j)) -
      Quiver.pathPotential w Vertex.anchor (Vertex.group (label i)) ≤
      net j-net i-rate*(earn j-earn i) at hh
    change net i + -Quiver.pathPotential w Vertex.anchor (Vertex.group (label i)) +
      rate*(earn j-earn i) ≤ net j + -Quiver.pathPotential w Vertex.anchor (Vertex.group (label j))
    linarith only [hh]
  · intro g
    have hh := he (Edge.cap (label := label) (earn := earn) g)
    change Quiver.pathPotential w Vertex.anchor Vertex.anchor -
      Quiver.pathPotential w Vertex.anchor (Vertex.group g) ≤ cap g at hh
    change -Quiver.pathPotential w Vertex.anchor (Vertex.group g) ≤ cap g
    linarith only [hh,hz]

/-- Feasibility survives taking pointwise minima, even with interleaved labels. -/
theorem feasible_min {p q : G → ℝ} (hp : Feasible label earn net line rate p)
    (hq : Feasible label earn net line rate q) :
    Feasible label earn net line rate (fun g ↦ min (p g) (q g)) := by
  refine ⟨fun g ↦ le_min (hp.1 g) (hq.1 g),?_,?_⟩
  · intro i
    have h : line-net i ≤ min (p (label i)) (q (label i)) :=
      le_min (by linarith only [hp.2.1 i]) (by linarith only [hq.2.1 i])
    linarith only [h]
  · intro i j hij
    have hp' : net i + min (p (label i)) (q (label i)) +
        rate*(earn j-earn i)-net j ≤ p (label j) := by
      linarith only [hp.2.2 i j hij,min_le_left (p (label i)) (q (label i))]
    have hq' : net i + min (p (label i)) (q (label i)) +
        rate*(earn j-earn i)-net j ≤ q (label j) := by
      linarith only [hq.2.2 i j hij,min_le_right (p (label i)) (q (label i))]
    have h := le_min hp' hq'
    linarith only [h]

/-- A cycle certificate yields the globally least feasible payment, not just
the least within the auxiliary cap. -/
theorem pathPayment_least {cap : G → ℝ}
    (h : Quiver.HasNoNegativeCycle (edgeWeight label earn net line rate cap))
    {pay : G → ℝ} (hp : Feasible label earn net line rate pay) :
    pathPayment label earn net line rate cap ≤ pay := by
  obtain ⟨hf,hc⟩ := pathPayment_feasible label earn net line rate h
  let p := pathPayment label earn net line rate cap
  let q := fun g ↦ min (pay g) (p g)
  have hq : Feasible label earn net line rate q := feasible_min label earn net line rate hp hf
  have hqc : q ≤ cap := fun g ↦ (min_le_right _ _).trans (hc g)
  have hv {a b : Vertex label earn} (e : a ⟶ b) :
      paymentPotential label earn q b - paymentPotential label earn q a ≤
        edgeWeight label earn net line rate cap e :=
    paymentPotential_valid label earn net line rate hq hqc e
  intro g
  have hh := Quiver.le_pathPotential hv
    (a := (Vertex.anchor : Vertex label earn)) (t := Vertex.group g)
  change -q g - 0 ≤ Quiver.pathPotential (edgeWeight label earn net line rate cap)
    Vertex.anchor (Vertex.group g) at hh
  change p g ≤ pay g
  have hl : p g ≤ q g := by
    unfold p pathPayment
    linarith only [hh]
  exact hl.trans (min_le_left _ _)

/-- Cap-free feasibility is equivalent to existence of a cycle certificate.
If a payment exists, it supplies its own auxiliary cap. -/
theorem feasible_iff_cycle_certificate :
    (∃ pay, Feasible label earn net line rate pay) ↔
      ∃ cap : G → ℝ, Quiver.HasNoNegativeCycle (edgeWeight label earn net line rate cap) := by
  constructor
  · rintro ⟨pay,hp⟩
    exact ⟨pay,Quiver.hasNoNegativeCycle_of_potential
      (paymentPotential_valid label earn net line rate hp le_rfl)⟩
  · rintro ⟨cap,h⟩
    exact ⟨pathPayment label earn net line rate cap,
      (pathPayment_feasible label earn net line rate h).1⟩

/-- When feasible, the same payment minimizes every nonnegative-weight expectation. -/
theorem budget_feasible_iff [Fintype I] (d : FinDist I) {cap : G → ℝ}
    (h : Quiver.HasNoNegativeCycle (edgeWeight label earn net line rate cap)) (budget : ℝ) :
    (∃ pay, Feasible label earn net line rate pay ∧
      d.expect (fun i ↦ pay (label i)) ≤ budget) ↔
    d.expect (fun i ↦ pathPayment label earn net line rate cap (label i)) ≤ budget := by
  constructor
  · rintro ⟨pay,hp,hb⟩
    exact (d.expect_mono _ _
      (fun i ↦ pathPayment_least label earn net line rate h hp (label i))).trans hb
  · intro hb
    exact ⟨_,(pathPayment_feasible label earn net line rate h).1,hb⟩

/-- Interleaved labels can be impossible even at rate zero and unbounded budget.
Earnings 0,1,2,3, label A,B,B,A, net incomes 0,0,100,1.
Both within-label schedules are nondecreasing, but A to B requires
pay B ≥ pay A and B to A requires pay A ≥ pay B+99. -/
example : ¬ ∃ pay : Bool → ℝ,
    Feasible (fun i : Fin 4 ↦ decide (i = 1 ∨ i = 2)) (fun i ↦ (i.val:ℝ))
      (fun i ↦ if i = 2 then 100 else if i = 3 then 1 else 0) 0 0 pay := by
  rintro ⟨pay,h⟩
  have h1 := h.2.2 0 1 (by norm_num)
  have h2 := h.2.2 2 3 (by norm_num)
  norm_num at h1 h2
  linarith only [h1,h2]

end MathEconLib.Probability.FinDist.Examples.InformationRepair
