/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EarthThreshold
public import MathEconLibExamples.Macroeconomics.GalorWeil.EarthMaterials
public import MathEconLibExamples.Macroeconomics.GalorWeil.EarthFamilyRange
public import MathEconLibExamples.Macroeconomics.GalorWeil.EarthRebound
public import MathEconLibExamples.Macroeconomics.GalorWeil.EarthWitness

/-!
# Escape on a finite planet with a continuing solar flow

The theorem is about a specified post-takeoff continuation. It verifies the
energy equilibrium, family optimum and realized population transition, then
tests physical feasibility of their joint path. A shortage rules out that
continuation. No behavior after a shortage is imposed.
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth.Solar

/-- All economic statements refer to the same path and the same research choice. -/
structure EconomicPath (P : Solar) : Prop where
  energy : ∀ t, SpotEquilibrium (P.capital P.cohort t) (P.m / P.capital P.cohort t)
    P.a (P.cohort t) 0 P.S (P.market P.cohort t)
  knowledgeLaw : ∀ t, P.capital P.cohort (t+1) =
    P.capital P.cohort t * (1 + P.η * (P.market P.cohort t).research * P.cohort t)
  skillDemand : ∀ t, P.challenge t = P.θ * (P.η * (P.market P.cohort t).research * P.cohort t)
  optimal : ∀ t, solarFamily.IsChoice (P.gross P.cohort t) (P.wage t)
    (fun e => Return.H e (P.challenge t)) (P.children t) (P.school t)
  earns : ∀ t, P.wage t * P.human t = P.gross P.cohort (t+1)
  demography : ∀ t, P.cohort (t+1) = P.cohort t * P.children t
  populationLimit : Filter.Tendsto P.cohort Filter.atTop (nhds P.target)
  schoolLimit : Filter.Tendsto P.school Filter.atTop (nhds (1/2))
  birthLimit : Filter.Tendsto P.children Filter.atTop (nhds 1)
  ideaLimit : Filter.Tendsto (fun t => P.rate * P.cohort t) Filter.atTop (nhds (5 / P.θ))

theorem Regular.economic_path {P : Solar} (h : P.Regular) (hi : P.Ready) :
    P.EconomicPath := by
  refine ⟨h.spot h.cohort_pos, h.advance h.cohort_pos, h.challenge_eq,
    h.household hi, h.offspring_income, h.next_cohort hi, h.limit,
    schooling_tendsto_half h.exposure h.population, ?_,
    knowledge_growth_tendsto h.skills h.rate h.population⟩
  exact (replacement_tendsto_one h.exposure h.population).congr'
    (Filter.Eventually.of_forall fun t => (h.quantity hi t).symm)

/-- The adult consumption index eventually exceeds each finite target while
the two resource accounts remain solvent. -/
def Escape (P : Solar) (r R₀ b ℓ q W : ℝ) : Prop :=
  P.EconomicPath ∧ (∀ t, 0 < stockPath r R₀ (fun i => b * P.cohort i) t) ∧
    P.MaterialsFit ℓ q W ∧ (∀ y : ℝ, ∃ T : ℕ, ∀ t ≥ T, y < P.adult t)

/-- Necessary and sufficient for this candidate path. The renewable threshold
is weak. The comparison between material efficiency and output growth is strict. -/
theorem escape_iff {P : Solar} (h : P.Regular) (hi : P.Ready)
    {r R₀ b ℓ q W : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hR : 1 / 2 ≤ R₀)
    (hR1 : R₀ ≤ 1) (hb : 0 < b) (h0 : b * P.N₀ ≤ r / 4) (hℓ : 0 < ℓ) (hq : 0 ≤ q) :
    P.Escape r R₀ b ℓ q W ↔
    P.thresholdSun b r ≤ P.S ∧ q * (1 + 5 / P.θ) < 1 ∧ (∑' t, P.loss ℓ q t) ≤ W := by
  unfold Escape
  rw [h.sun_iff hr hr1 hR hR1 hb h0, h.materials_iff hℓ hq]
  exact ⟨fun hh => ⟨hh.2.1, hh.2.2.1⟩, fun hh =>
    ⟨h.economic_path hi, hh.1, hh.2, h.adult_unbounded hi⟩⟩

/-- More schooling offsets obsolescence exactly in the interior of the
particular human-capital technology used here. -/
theorem human_interior {P : Solar} {t : ℕ} (hd : 1 < P.challenge t) :
    P.human t = 1 / 2 := Return.human_capital_choice_high hd

def faster : Solar := { baseline with η := 2 / 5, θ := 10 }

/-- The same schooling and fertility histories can conceal radically different
material use. The faster path exceeds every finite reserve, even though the
solar flow and the biological path coincide. -/
theorem same_families_different_materials :
    baseline.Escape 1 (1/2) (1/20) (1/1000) (3/4) 1 ∧
    faster.EconomicPath ∧ faster.S = baseline.S ∧
    faster.cohort = baseline.cohort ∧ faster.school = baseline.school ∧
    faster.children = baseline.children ∧
    (∀ W : ℝ, ¬ faster.MaterialsFit (1/1000) (3/4) W) := by
  obtain ⟨h, hi, _, _, hland, hcons, hm⟩ := baseline_escape
  have hf : faster.Regular := by constructor <;> norm_num [faster, baseline]
  have he : faster.exposure = baseline.exposure := by
    unfold Solar.exposure Solar.rate Solar.effort
    dsimp [faster, baseline]
    ring
  have hready : faster.Ready := by
    unfold Ready upper target
    rw [he]
    exact hi
  have hco : faster.cohort = baseline.cohort := by
    unfold cohort
    rw [he]
    rfl
  have hd : ∀ t, faster.challenge t = baseline.challenge t := by
    intro t
    rw [challenge, challenge, he, hco]
  refine ⟨⟨h.economic_path hi, hland, hm, hcons⟩, hf.economic_path hready, rfl,
    hco, ?_, ?_, ?_⟩
  · funext t
    rw [school, school, hd t]
  · funext t
    rw [hf.quantity hready, h.quantity hi, hd t]
  · intro W hW
    obtain ⟨T, ht⟩ := hf.material_failure (ℓ := 1/1000) (q := 3/4)
      (by norm_num) (by norm_num) (by norm_num [faster]) W
    exact (hW T).not_gt ht

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth.Solar
end
