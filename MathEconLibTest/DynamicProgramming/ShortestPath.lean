/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib
import MathEconLibExamples.DynamicProgramming.ShortestPath

/-! Signature and control examples for
`MathEconLib/DynamicProgramming/ShortestPath.lean`: the drift-certificate
uniqueness theorem, the sharp statewise residual bound, the job-search
consumer with numeric controls (`p = 1/2`, `κ = 3`, so the value at the
searching state is `-6`, the potential there is `2`, and the sharpness
error is `3 * 2 = 6`), and the self-loop counterexample. -/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming.StochasticBellman



/-- (1) Uniqueness under a drift certificate, at the general signature. -/
example {S A : Type*} [Fintype S] [DecidableEq S] {M : Model S A}
    (C : DriftCertificate M) {u w : S → ℝ} (hu : bellman M 1 u = u)
    (hu0 : ∀ s ∈ C.exit, u s = 0) (hw : bellman M 1 w = w)
    (hw0 : ∀ s ∈ C.exit, w s = 0) : u = w :=
  C.eq_of_solves (M := M) hu hu0 hw hw0

/-- (2) The statewise residual bound, at the general signature: the error
at `s` is at most the residual scale `ε` times the state's own potential. -/
example {S A : Type*} [Fintype S] [DecidableEq S] {M : Model S A}
    (C : DriftCertificate M) {u v : S → ℝ} {ε : ℝ}
    (hu : bellman M 1 u = u) (hu0 : ∀ s ∈ C.exit, u s = 0)
    (hv0 : ∀ s ∈ C.exit, v s = 0) (hε : 0 ≤ ε)
    (hres : ∀ s ∉ C.exit, |bellman M 1 v s - v s| ≤ ε * C.cost s) (s : S) :
    |u s - v s| ≤ ε * C.potential s :=
  C.abs_sub_le (M := M) hu hu0 hv0 hε hres s

/-- (2), ratio form: the potential/cost ratio plays the `(1 - β)⁻¹` role. -/
example {S A : Type*} [Fintype S] [DecidableEq S] {M : Model S A}
    (C : DriftCertificate M) {u v : S → ℝ} {ε : ℝ}
    (hu : bellman M 1 u = u) (hu0 : ∀ s ∈ C.exit, u s = 0)
    (hv0 : ∀ s ∈ C.exit, v s = 0) (hε : 0 ≤ ε)
    (hres : ∀ s ∉ C.exit, |bellman M 1 v s - v s| ≤ ε * C.cost s)
    {s : S} (hs : s ∉ C.exit) :
    |u s - v s| ≤ (ε * C.cost s) * (C.potential s / C.cost s) :=
  C.abs_sub_le_div (M := M) hu hu0 hv0 hε hres hs

/-- (3) Job search: the exhibited value solves the Bellman equation. -/
example (κ p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    bellman (jobSearch κ p hp0 hp1) 1 (jobSearchValue κ p) = jobSearchValue κ p :=
  jobSearch_bellman κ p hp0 hp1

/-- (3) Job search: uniqueness as a corollary of (1). -/
example (κ p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) {u : Fin 2 → ℝ}
    (hu : bellman (jobSearch κ p hp0 hp1) 1 u = u)
    (hu0 : ∀ s ∈ (jobSearchCertificate κ p hp0 hp1).exit, u s = 0) :
    u = jobSearchValue κ p :=
  jobSearch_unique κ p hp0 hp1 hu hu0

/-- (3) Job search: the residual bound as a corollary of (2). -/
example (κ p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) {v : Fin 2 → ℝ}
    (hv0 : ∀ s ∈ (jobSearchCertificate κ p hp0 hp1).exit, v s = 0) {ε : ℝ}
    (hε : 0 ≤ ε) (hres : |bellman (jobSearch κ p hp0 hp1) 1 v 1 - v 1| ≤ ε) :
    |jobSearchValue κ p 1 - v 1| ≤ ε * p⁻¹ :=
  jobSearch_residual κ p hp0 hp1 hv0 hε hres

/-- Numeric control: with `κ = 3` and `p = 1 / 2`, the job-search value at
the searching state is `-3 / (1 / 2) = -6`. -/
example : jobSearchValue 3 (1 / 2) 1 = -6 := by
  norm_num [jobSearchValue]

/-- Numeric control: with `p = 1 / 2`, the certificate potential at the
searching state — its expected exit time — is `2`. -/
example :
    (jobSearchCertificate 3 (1 / 2) (by norm_num) (by norm_num)).potential 1 = 2 := by
  norm_num [jobSearchCertificate]

/-- Drift control: at the searching state, the certificate's drift
inequality for `κ = 3`, `p = 1 / 2` is the statement that the expected
potential next period is at most `potential 1 - cost 1`; the two numeric
controls above evaluate the right-hand side to `2 - 1 = 1`, and the
expectation to `(1 / 2) * 0 + (1 / 2) * 2 = 1`, so the inequality is in
fact an equality there. -/
example :
    ((jobSearch 3 (1 / 2) (by norm_num) (by norm_num)).row 1 0).expect
        (jobSearchCertificate 3 (1 / 2) (by norm_num) (by norm_num)).potential ≤
      (jobSearchCertificate 3 (1 / 2) (by norm_num) (by norm_num)).potential 1 -
        (jobSearchCertificate 3 (1 / 2) (by norm_num) (by norm_num)).cost 1 :=
  (jobSearchCertificate 3 (1 / 2) (by norm_num) (by norm_num)).drift 1
    (by decide) 0 (by decide)

/-- Sharpness control: for `κ = 3`, `p = 1 / 2` the zero trial table has
residual exactly `3` at the searching state and value error exactly
`3 * 2 = 6` — the bound of (2) is attained. -/
example :
    |bellman (jobSearch 3 (1 / 2) (by norm_num) (by norm_num)) 1 (0 : Fin 2 → ℝ) 1 -
      (0 : Fin 2 → ℝ) 1| = 3 ∧
    |jobSearchValue 3 (1 / 2) 1 - (0 : Fin 2 → ℝ) 1| = 3 * (1 / 2 : ℝ)⁻¹ :=
  jobSearch_sharp 3 (1 / 2) (by norm_num) (by norm_num) (by norm_num)

/-- (4) The counterexample: on the self-loop, two distinct finite tables
both solve the undiscounted Bellman equation. -/
example :
    ∃ u w : Fin 1 → ℝ, bellman loopModel 1 u = u ∧ bellman loopModel 1 w = w ∧
      u ≠ w :=
  loopModel_two_solutions

/-- (4) No drift certificate with empty exit set exists for the self-loop:
the drift premise cannot be dropped. -/
example : ¬ ∃ C : DriftCertificate loopModel, C.exit = ∅ :=
  loopModel_no_certificate

/-- (4) A certificate for the self-loop exists only with the state declared
an exit — the value pinned by fiat. -/
example : ∃ C : DriftCertificate loopModel, C.exit = {0} :=
  loopModel_certificate_pins

#print axioms DriftCertificate.eq_of_solves
#print axioms DriftCertificate.abs_sub_le
#print axioms DriftCertificate.abs_sub_le_div
#print axioms DriftCertificate.bellman_shift_le
#print axioms DriftCertificate.le_bellman_shift
#print axioms jobSearch_bellman
#print axioms jobSearch_unique
#print axioms jobSearch_residual
#print axioms jobSearch_sharp
#print axioms loopModel_bellman
#print axioms loopModel_two_solutions
#print axioms loopModel_no_certificate
#print axioms loopModel_certificate_pins
