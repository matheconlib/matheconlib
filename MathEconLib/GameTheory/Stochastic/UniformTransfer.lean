/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.GameTheory.Stochastic.Abel
public import MathEconLib.GameTheory.Stochastic.PayoffBounds

/-!
# Transporting uniform payoff certificates from averages to discounting

The Abel comparison in `MathEconLib.GameTheory.Stochastic.Abel` (PR #1050) is stated for
bare real sequences, and its pull request defers the stream-level use: the comparison
"can later be used on payoff streams, on a stream and a constant target, or on the streams
for an incumbent and a deviation." This module is that layer.

`discounted_le_add_of_average_le_add_uniform` lifts the comparison to the payoff streams
of a finite stochastic game: if the averages of one profile's stream are at most the
averages of another's plus `ε` at every horizon `n ≥ N`, and one bound `B` covers the
streams of *every* profile, then the same comparison holds for the normalized discounted
payoffs at every rate `l ∈ (0, 1)`, with the explicit extra error `2 * B * N * l` for the
short prefix. The bound `B` is the one supplied by `Game.stage_bound` (PR #1049), so the
two drafts above are consumed here, not reproved.

The equilibrium-facing form is `uniform_transfer_certificate`: a profile whose payoff is
certified `ε`-good against all unilateral deviations in the average sense, with one
cutoff `N` for all horizons, is certified `(ε + 2 * B * N * l)`-good against all
unilateral deviations in the discounted sense, for every rate `l ∈ (0, 1)` simultaneously
and with the same cutoff. This is the average-to-discounted transport that the uniform
equilibrium roadmap (#856, Phase 3) and the design discussion (#991) call for. No
equilibrium predicate exists yet on the UG3 base, so the two certificate predicates are
defined here.

The error term is load-bearing: with error `ε` alone the transport is false. A short
prefix is invisible to long averages, but it can dominate when the decision maker is
sufficiently impatient. With weights `l * (1 - l)^t`, the date-zero spike of size `2`
is worth `2 * l`, which vanishes in the patient limit `l ↓ 0` and exceeds `1` when
`l > 1 / 2`. Even for arbitrarily patient players, the comparison with `ε = 0` and no
prefix error can fail. Playing `true` only at date `0` ties the averages of playing
it only at date `1` from horizon `2` on, yet earns an extra `l ^ 2`. The test file
proves both negative examples.

## References

* Yannik Ole Schiffner (2026), *Uniform equilibrium in finite stochastic games*.
  [DOI: 10.5281/zenodo.25498111](https://doi.org/10.5281/zenodo.25498111).
* MathEconLib issues #856 (uniform-equilibrium roadmap) and #991 (Phase 1 design),
  and pull requests #1049 (reward bounds) and #1050 (Abel comparison).
-/

@[expose] public section

namespace MathEconLib.GameTheory.Stochastic

variable {I : Type*} {S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type*} [∀ s i, Fintype (A s i)] (G : Game A)

namespace Game

/-- A uniform absolute bound on the one-stage rewards bounds every profile's payoff
stream at every state, player, and date. This is `abs_stage_le_of_forall` read through
`stream`, which is `stage` from the empty history. -/
theorem abs_stream_le_of_forall {B : ℝ}
    (hB : ∀ s i (a : JointAction A s), |(G.stageGame s).payoff i a| ≤ B)
    (σ : Profile A) (s : S) (i : I) (t : ℕ) : |G.stream s σ i t| ≤ B :=
  G.abs_stage_le_of_forall hB σ i t [] s

end Game

/-- **Stream-level Abel transport, at one state and player.** If the averages of
profile `σ`'s payoff stream at `(s, i)` are at most the averages of profile `τ`'s plus
`ε` at every horizon `n ≥ N`, and one bound `B` covers the streams of every profile,
then the normalized discounted payoffs at `(s, i)` obey the same comparison at every
rate `l ∈ (0, 1)`, with the explicit prefix error `2 * B * N * l`.

This is `discounted_le_add_of_average_le_add` (PR #1050) applied to the two streams at
`(s, i)`; the bound `B` is the one provided by `Game.stage_bound` (PR #1049). The
uniform form `discounted_le_add_of_average_le_add_uniform` is the same statement with
the average hypothesis at every state and player, and the equilibrium corollary
`uniform_transfer_certificate` consumes this pointwise form, since a deviation
certificate at player `i` controls the averages only at that player. -/
theorem discounted_le_add_of_average_le_add_at
    {B ε : ℝ} {N : ℕ} (hε : 0 ≤ ε) (σ τ : Profile A)
    (hB : ∀ (ρ : Profile A) (s : S) (i : I) (t : ℕ), |G.stream s ρ i t| ≤ B)
    (s : S) (i : I)
    (havg : ∀ n : ℕ, N ≤ n →
      average (G.stream s σ i) n ≤ average (G.stream s τ i) n + ε)
    {l : ℝ} (hl : l ∈ Set.Ioo 0 1) :
    discounted (G.stream s σ i) l ≤ discounted (G.stream s τ i) l + (ε + 2 * B * N * l) :=
  discounted_le_add_of_average_le_add (fun t ↦ hB σ s i t) (fun t ↦ hB τ s i t) hε
    (fun n hn ↦ havg n hn) hl.1 hl.2.le

/-- **Stream-level Abel transport.** If the averages of profile `σ`'s payoff streams are
at most the averages of profile `τ`'s plus `ε` at every horizon `n ≥ N`, uniformly over
initial states and players, and one bound `B` covers the streams of every profile, then
the normalized discounted payoffs obey the same comparison at every rate `l ∈ (0, 1)`,
with the explicit prefix error `2 * B * N * l`. -/
theorem discounted_le_add_of_average_le_add_uniform
    {B ε : ℝ} {N : ℕ} (hε : 0 ≤ ε) (σ τ : Profile A)
    (hB : ∀ (ρ : Profile A) (s : S) (i : I) (t : ℕ), |G.stream s ρ i t| ≤ B)
    (havg : ∀ (s : S) (i : I) (n : ℕ), N ≤ n →
      average (G.stream s σ i) n ≤ average (G.stream s τ i) n + ε)
    (s : S) (i : I) {l : ℝ} (hl : l ∈ Set.Ioo 0 1) :
    discounted (G.stream s σ i) l ≤ discounted (G.stream s τ i) l + (ε + 2 * B * N * l) :=
  discounted_le_add_of_average_le_add_at G hε σ τ hB s i (fun n hn ↦ havg s i n hn) hl

/-- The average-side uniform certificate: from every initial state, no unilateral
deviation from `σ` gains more than `ε` on any average of length at least `N`. One cutoff
`N` works for all states, players, deviations, and horizons. -/
def UniformAverageCertificate (σ : Profile A) (N : ℕ) (ε : ℝ) : Prop :=
  ∀ (s : S) (i : I) (τ : Profile A), (∀ j, j ≠ i → τ j = σ j) →
    ∀ n ≥ N, average (G.stream s τ i) n ≤ average (G.stream s σ i) n + ε

/-- The discounted-side uniform certificate with the transported error: from every
initial state, no unilateral deviation from `σ` gains more than `ε + 2 * B * N * l` on
the normalized discounted payoff, at every rate `l ∈ (0, 1)` simultaneously and with the
same cutoff `N` as the average-side certificate. -/
def UniformTransferCertificate (σ : Profile A) (B : ℝ) (N : ℕ) (ε : ℝ) : Prop :=
  ∀ (s : S) (i : I) (τ : Profile A), (∀ j, j ≠ i → τ j = σ j) →
    ∀ l ∈ Set.Ioo (0 : ℝ) 1,
      discounted (G.stream s τ i) l ≤ discounted (G.stream s σ i) l + (ε + 2 * B * N * l)

/-- **Uniform-payoff transfer certificate.** An average-side uniform certificate
transports to the discounted side: if `σ` is `ε`-good against all unilateral deviations
in the average sense with cutoff `N`, then `σ` is `(ε + 2 * B * N * l)`-good against all
unilateral deviations in the discounted sense for every `l ∈ (0, 1)`, with the same
cutoff `N` and with `B` the uniform stream bound of `Game.stage_bound` (PR #1049). -/
theorem uniform_transfer_certificate {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (σ : Profile A)
    (hσ : UniformAverageCertificate G σ N ε) :
    ∃ B : ℝ, 0 ≤ B ∧ UniformTransferCertificate G σ B N ε := by
  obtain ⟨B, hB0, hBall⟩ := Game.stage_bound G
  refine ⟨B, hB0, fun s i τ hτ l hl ↦ ?_⟩
  exact discounted_le_add_of_average_le_add_at G hε τ σ
    (fun ρ s i t ↦ hBall ρ i t [] s) s i (fun n hn ↦ hσ s i τ hτ n hn) hl

end MathEconLib.GameTheory.Stochastic
