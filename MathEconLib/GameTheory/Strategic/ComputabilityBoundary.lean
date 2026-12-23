/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.GameTheory.Strategic.Existence

/-!
# The existence/computability boundary for equilibria

Boundary marker after anthropics/crypto-notes note 000054 (CC0-1.0),
which formalizes Nash-equilibrium hardness from LPN through the
End-of-Line problem. This file does **not** prove any hardness result.
It builds the statement layer that keeps the two sides of the boundary
machine-distinguishable in MathEconLib:

* **Existence.** `StrategicGame.exists_isFiniteMixedNash` (and the
  Kakutani/Brouwer route behind it) shows every finite game *has* a mixed
  equilibrium. The construction is non-effective: it passes through a
  fixed-point theorem and classical choice.
* **Computability.** An *effective* equilibrium result is strictly more
  data: a single computable function assigning an equilibrium to every
  game, with a proof of correctness (`EquilibriumAlgorithm`). Note
  000054's theorem — under LPN hardness, no polynomial-size circuit finds
  equilibria in the games it generates except with negligible
  probability — is the kind of statement that lives on this side.

`ComputabilityStatus` is the marker: an `EquilibriumClaim` bundles a
profile, its equilibrium proof, and its status, so a downstream theorem
can declare, in its statement, which side of the boundary it uses.
`exists_equilibriumClaim` shows the existing existence theorem wearing
the `existenceOnly` marker; `EquilibriumAlgorithm.toClaim` produces
`effective` claims. No result in this file promotes an `existenceOnly`
claim to an `effective` one: the promotion would be exactly the extra
data (a uniform algorithm) that the existence proof does not contain.

The End-of-Line interface of note 000054 is included as definitions
(`EndOfLine`, `EndOfLine.IsLooseEnd`) together with the composition
shape (`EndOfLineReduction.toSolver`): *if* a reduction from
End-of-Line to equilibrium-finding is supplied as data, an equilibrium
algorithm would solve End-of-Line. A future PPAD-hardness statement for
MathEconLib games would be a term of `EndOfLineReduction`; the
reduction itself is not constructed here.

## Main declarations

* `ComputabilityStatus`: the two-sided marker, with `DecidableEq`.
* `EquilibriumClaim`: profile + equilibrium proof + status.
* `exists_equilibriumClaim`: finite equilibrium existence, marked
  `existenceOnly`.
* `EquilibriumAlgorithm`: a computable, uniformly correct equilibrium
  finder — the extra data on the effective side.
* `EndOfLine`, `EndOfLine.IsLooseEnd`, `EndOfLineReduction`,
  `EndOfLineSolver`: the PPAD interface of note 000054, as data.
-/

@[expose] public section

namespace MathEconLib.GameTheory

/-- The computability status of an equilibrium assertion.

`existenceOnly` records that an equilibrium is known to exist (typically
by a fixed-point argument) with no procedure supplied. `effective`
records that the assertion is backed by an `EquilibriumAlgorithm`: one
computable function, correct for every game in the class. The two are
distinguishable in statements and by `decide`. -/
inductive ComputabilityStatus where
  /-- An equilibrium exists; no algorithm is part of the assertion. -/
  | existenceOnly : ComputabilityStatus
  /-- The assertion is backed by a computable equilibrium algorithm. -/
  | effective : ComputabilityStatus
deriving DecidableEq, Repr, Inhabited

namespace StrategicGame

/-- An equilibrium assertion about a finite game, marked with its
computability status: a profile, a proof that it is a finite mixed
equilibrium, and the side of the existence/computability boundary the
assertion lives on. -/
structure EquilibriumClaim {ι : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] (G : StrategicGame ι A ℝ) where
  /-- The equilibrium profile. -/
  profile : FiniteMixedStrategy A
  /-- The profile is a finite mixed Nash equilibrium. -/
  isNash : G.IsFiniteMixedNash profile
  /-- Which side of the boundary this assertion lives on. -/
  status : ComputabilityStatus

/-- **Existence side of the boundary.** Every finite game with nonempty
finite action spaces has an equilibrium claim, marked `existenceOnly`:
this is `StrategicGame.exists_isFiniteMixedNash` wearing the marker.
The construction is `noncomputable` — the fixed-point proof supplies no
procedure, and the profile is extracted by classical choice — and the
marker records exactly that. -/
noncomputable def exists_equilibriumClaim {ι : Type*} {A : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (G : StrategicGame ι A ℝ) : EquilibriumClaim G :=
  let h := G.exists_isFiniteMixedNash
  ⟨Classical.choose h, Classical.choose_spec h, ComputabilityStatus.existenceOnly⟩

/-- The claim produced by the existence theorem carries the
`existenceOnly` marker, by construction. -/
theorem exists_equilibriumClaim_status {ι : Type*} {A : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (G : StrategicGame ι A ℝ) :
    (exists_equilibriumClaim G).status = ComputabilityStatus.existenceOnly :=
  rfl

/-- The marker never changes the mathematics: whatever its status, a
claim's profile is an equilibrium. Status is metadata about *how* the
equilibrium is known, layered over the same `IsFiniteMixedNash`
predicate used by the unmarked theory. -/
theorem EquilibriumClaim.isNash_of_status {ι : Type*} {A : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (A i)] {G : StrategicGame ι A ℝ}
    (c : EquilibriumClaim G) : G.IsFiniteMixedNash c.profile :=
  c.isNash

/-- **Effective side of the boundary.** An equilibrium algorithm: a
single computable function assigning a profile to every finite game,
together with a proof that the assigned profile is always an
equilibrium. This is strictly more data than existence — the function
itself, not a per-game choice — and it is the kind of object that
complexity lower bounds (such as note 000054's, under its hardness
assumption) rule out for restricted computational models. No instance
of this structure is constructed in MathEconLib at present. -/
structure EquilibriumAlgorithm (ι : Type*) (A : ι → Type*) [∀ i, Fintype (A i)] where
  /-- The profile the algorithm outputs on a game. -/
  run : StrategicGame ι A ℝ → FiniteMixedStrategy A
  /-- The output is an equilibrium, for every game in the class. -/
  run_isNash : ∀ (G : StrategicGame ι A ℝ) [Fintype ι] [DecidableEq ι]
    [∀ i, Nonempty (A i)], G.IsFiniteMixedNash (run G)

/-- An equilibrium algorithm produces `effective` claims: the same
profile and equilibrium predicate as the existence side, with the
status flipped and a uniform procedure behind it. -/
def EquilibriumAlgorithm.toClaim {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    (alg : EquilibriumAlgorithm ι A) (G : StrategicGame ι A ℝ) [Fintype ι]
    [DecidableEq ι] [∀ i, Nonempty (A i)] : EquilibriumClaim G :=
  ⟨alg.run G, alg.run_isNash G, ComputabilityStatus.effective⟩

/-- Claims coming from an algorithm carry the `effective` marker. -/
theorem EquilibriumAlgorithm.toClaim_status {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] (alg : EquilibriumAlgorithm ι A)
    (G : StrategicGame ι A ℝ) [Fintype ι] [DecidableEq ι] [∀ i, Nonempty (A i)] :
    (alg.toClaim G).status = ComputabilityStatus.effective :=
  rfl

/-- The two markers are different: an assertion cannot silently pass
from one side of the boundary to the other. -/
theorem existenceOnly_ne_effective :
    ComputabilityStatus.existenceOnly ≠ ComputabilityStatus.effective :=
  ComputabilityStatus.noConfusion

end StrategicGame

/-! ## The End-of-Line interface (note 000054)

End-of-Line is the PPAD-complete problem through which note 000054
states equilibrium hardness: given circuits stepping forward and
backward along lines in an exponentially large graph, plus the start of
one line, find another loose end. The definitions below are the
interface only — the graph is the Boolean cube, the circuits are plain
functions, and a loose end is a vertex where the two circuits disagree
about the line structure. No hardness theorem is stated or proved. -/

/-- An End-of-Line instance on the `n`-dimensional Boolean cube:
successor and predecessor circuits, with the all-`false` vertex a
genuine start (its successor is not itself). -/
structure EndOfLine (n : ℕ) where
  /-- The successor circuit. -/
  succ : (Fin n → Bool) → (Fin n → Bool)
  /-- The predecessor circuit. -/
  pred : (Fin n → Bool) → (Fin n → Bool)
  /-- The start vertex `0` is not a self-loop. -/
  succ_zero_ne : succ (fun _ ↦ false) ≠ (fun _ ↦ false)

namespace EndOfLine

/-- A loose end: a vertex other than the start at which the successor
and predecessor circuits fail to undo each other — the vertex is an
endpoint of one of the lines. -/
def IsLooseEnd {n : ℕ} (E : EndOfLine n) (v : Fin n → Bool) : Prop :=
  v ≠ (fun _ ↦ false) ∧ (E.pred (E.succ v) ≠ v ∨ E.succ (E.pred v) ≠ v)

/-- Deciding loose ends is a finite check: the predicate is decidable
for each vertex (equality of functions on a finite cube is decidable),
so an End-of-Line *solver* below is a search over a finite type, not
an oracle. -/
instance {n : ℕ} (E : EndOfLine n) (v : Fin n → Bool) :
    Decidable (E.IsLooseEnd v) :=
  inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

end EndOfLine

/-- A solver for End-of-Line instances of every dimension: a computable
function returning a loose end, with its correctness proof. This is
the target object on the hard side of the boundary — note 000054's
chain shows equilibrium-finding is at least as hard as producing one
of these, under its assumptions. -/
structure EndOfLineSolver where
  /-- The loose end the solver returns. -/
  solve : ∀ {n : ℕ}, EndOfLine n → (Fin n → Bool)
  /-- The returned vertex is a loose end. -/
  solve_isLooseEnd : ∀ {n : ℕ} (E : EndOfLine n), E.IsLooseEnd (solve E)

/-- A reduction from End-of-Line to equilibrium-finding, as data: a way
to encode an End-of-Line instance as a finite game and to decode an
equilibrium of that game back into a loose end. Supplying a term of
this structure is precisely the mathematical content of a
PPAD-hardness proof for equilibrium-finding; this file states the shape
and proves only the composition below. -/
structure EndOfLineReduction (ι : Type) (A : ι → Type) [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] where
  /-- Encode an End-of-Line instance as a game. -/
  encode : ∀ {n : ℕ}, EndOfLine n → StrategicGame ι A ℝ
  /-- Decode an equilibrium profile of the encoded game as a vertex. -/
  decode : ∀ {n : ℕ} (E : EndOfLine n),
    StrategicGame.FiniteMixedStrategy A → (Fin n → Bool)
  /-- Decoding an equilibrium of the encoded game yields a loose end. -/
  decode_isLooseEnd : ∀ {n : ℕ} (E : EndOfLine n)
    (σ : StrategicGame.FiniteMixedStrategy A),
    (encode E).IsFiniteMixedNash σ → E.IsLooseEnd (decode E σ)

namespace EndOfLineReduction

/-- **Composition at the interface.** An equilibrium algorithm and an
End-of-Line reduction compose to an End-of-Line solver: encode, run the
algorithm, decode. This is the only direction proved here, and it is
the reason the boundary matters: any future hardness of End-of-Line
transfers, through a supplied `EndOfLineReduction`, to the
non-existence of an `EquilibriumAlgorithm` in the corresponding
computational model. -/
def toSolver {ι : Type} {A : ι → Type} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (R : EndOfLineReduction ι A)
    (alg : StrategicGame.EquilibriumAlgorithm ι A) : EndOfLineSolver where
  solve {n} E := R.decode E (alg.run (R.encode E))
  solve_isLooseEnd {_n} E := R.decode_isLooseEnd E _ (alg.run_isNash _)

end EndOfLineReduction

end MathEconLib.GameTheory
