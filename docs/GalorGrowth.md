# Galor growth models in Lean

The four sources below share an economic question. When does a change in
individual choices or research technology alter the economy's trajectory?
The modules prove selected results from each source. The worked examples,
bounds and alternative assumptions are identified separately below.

Each module lives under [GalorWeil](../MathEconLibExamples/Macroeconomics/GalorWeil).
Import just the result you need. The following proof gives a single date
after which capability strictly exceeds the difficulty of every indispensable
task.

```lean
import MathEconLibExamples.Macroeconomics.GalorWeil.InnovationCrossing

open MathEconLibExamples.Macroeconomics.GalorWeil.ThirdTransition

example {ι : Type*} (J : Finset ι) (hne : J.Nonempty) (s : ι → ℝ)
    (d : Dynamics) (hd : d.Valid) (hT : d.T = threshold J hne s)
    (hη : MonotoneOn d.eta (Set.Ioi 0))
    {A M : ℝ} (hA : 0 < A) (hM : 0 < M) :
    ∃ N : ℕ, ∀ t ≥ N, ∀ j ∈ J, s j < (d.stocks A M t).2 := by
  obtain ⟨N, hN⟩ := Dynamics.eventually_operational hd hη hA hM
  have h : Feasible J s d.T := (threshold_le_iff J hne s d.T).mp hT.ge
  exact ⟨N, fun t ht j hj => (h j hj).trans_lt (hN t ht).1⟩
```

## 1. Fertility and schooling

[Galor and Weil (2000), Sections I–II](https://doi.org/10.1257/aer.90.4.806)
supply the household problem and demographic feedback. Start with
[FertilityPolicy](../MathEconLibExamples/Macroeconomics/GalorWeil/FertilityPolicy.lean)
and [FamilySeparation](../MathEconLibExamples/Macroeconomics/GalorWeil/FamilySeparation.lean).
For viable income, first maximize the return to schooling per unit of parental
time, then evaluate the conditional fertility rule. The proof handles the
subsistence constraint and zero schooling.

**Constructed path.** In [ReturnResult](../MathEconLibExamples/Macroeconomics/GalorWeil/ReturnResult.lean),
the economy clears both the schooling and consumption floors at date 4 and
returns to the joint corner at date 5. The state still moves at date 5.
The dates follow from the example's primitives. They are not a historical
calibration. [UnifiedInada](../MathEconLibExamples/Macroeconomics/GalorWeil/UnifiedInada.lean)
preserves the path while changing the innovation function near zero schooling.
[UnifiedInadaShape](../MathEconLibExamples/Macroeconomics/GalorWeil/UnifiedInadaShape.lean)
checks strict concavity and an unbounded right marginal gain for that construction.

## 2. Hereditary preferences and selection

[Galor and Moav (2002), equations (3)–(9), (13)–(22), (25) and Appendix 1](https://warwick.ac.uk/fac/soc/economics/staff/omoav/qjec_117_04_1133_0.pdf)
allow households to differ in how much they value child quality.
[UnifiedMoav](../MathEconLibExamples/Macroeconomics/GalorWeil/UnifiedMoav.lean)
tracks the next population share of type $a$ as
$q' = q n_a/[q n_a + (1-q)n_b]$. At an interior share and positive mean
fertility, type $a$ gains share exactly when it has more children.
[UnifiedChoices](../MathEconLibExamples/Macroeconomics/GalorWeil/UnifiedChoices.lean)
connects type-specific schooling optima to this recursion.

[UnifiedMoavWage](../MathEconLibExamples/Macroeconomics/GalorWeil/UnifiedMoavWage.lean)
proves uniqueness of a positive clearing wage at a given state. Existence
uses a positive wage bracket. Viability at its lower endpoint guarantees
viability at the clearing wage. A full path still needs those premises at
each date. The [test](../MathEconLibTest/Macroeconomics/GalorMoav.lean)
checks a wage in $[2,4]$ and separately shows how doubling both incomes can
reverse the ranking of fertility at fixed schooling.

**Changing the assumptions.** The growth barrier in the main model uses
a sufficient condition from A5. [UnifiedMoavLimit](../MathEconLibExamples/Macroeconomics/GalorWeil/UnifiedMoavLimit.lean)
studies a different regime with a uniform fertility disadvantage and
contraction. It proves why that contraction excludes the positive A5 barrier.

## 3. The Chapter 5 transition rules

[Galor (2011), *Unified Growth Theory*, Chapter 5, §§5.4–5.6](https://doi.org/10.1515/9781400838868-006)
uses unit schooling time cost. [UnifiedHousehold](../MathEconLibExamples/Macroeconomics/GalorWeil/UnifiedHousehold.lean)
reuses the household proof with $h(e)^\beta$ in the schooling problem.
Set $\beta=1$ for the book or use type-specific weights for Galor–Moav.
[UnifiedBook](../MathEconLibExamples/Macroeconomics/GalorWeil/UnifiedBook.lean)
keeps four state coordinates in the constrained region and projects to three
in the unconstrained region. The [test](../MathEconLibTest/Macroeconomics/GalorBook.lean)
proves the formulas agree in the shared coordinates at the cutoff.

**Conditional implications.** Given a viable path, schooling onset from
uneducated parents, ordered innovation, the cutoff and human-capital
restrictions, and sufficient accumulated technology, `permanent_escape`
excludes the joint corner thereafter. [UnifiedRecurrence](../MathEconLibExamples/Macroeconomics/GalorWeil/UnifiedRecurrence.lean)
proves that innovation exceeds the schooling threshold arbitrarily late.
The result allows intervening dates with zero schooling.

[UnifiedBoundary](../MathEconLibExamples/Macroeconomics/GalorWeil/UnifiedBoundary.lean)
examines the zero-growth boundary in footnote 16. A concave, nondecreasing
slice with zero right derivative at zero is flat.
[UnifiedBookRepair](../MathEconLibExamples/Macroeconomics/GalorWeil/UnifiedBookRepair.lean)
constructs a flat slice that preserves all dates of the example. The cap
relaxes strict shape restrictions.

## 4. The transition to autonomous innovation

[Galor (2026), *The Third Great Transition*, equations (6), (8)–(13) and Proposition 1](https://www.ifo.de/DocDL/cesifo1_wp13163.pdf)
distinguishes feasible tasks from positive autonomous innovation.
[InnovationTasks](../MathEconLibExamples/Macroeconomics/GalorWeil/InnovationTasks.lean)
takes the maximum difficulty $T$ over a finite nonempty set. At $M=T$ every
task is feasible and autonomous flow is zero. The flow becomes positive for
$M>T$. [InnovationDynamics](../MathEconLibExamples/Macroeconomics/GalorWeil/InnovationDynamics.lean)
proves the growth comparison for knowledge $A$ and capability $M$ at the
same stocks, holding the human inputs fixed.

The earlier [environmental example](../MathEconLibExamples/Macroeconomics/GalorWeil/AutonomousInnovation.lean)
takes the threshold as given. `effective_eq_autonomous` in `InnovationTasks`
recovers its autonomous channel at $p=q=2$ and $\chi=\theta=1$.

**A finite-time bound.** [InnovationCrossing](../MathEconLibExamples/Macroeconomics/GalorWeil/InnovationCrossing.lean)
proves the threshold-crossing conclusion of Proposition 1. Under `Dynamics.Valid`,
positive starting stocks and nondecreasing human productivity, the human
research channel adds at least

$$
\Delta = (A_0/T)^\xi H_M(M_0) M_0 > 0
$$

to capability each period up to crossing. Here $H_M$ is the intensity of
human research directed toward machine capability. Any integer $N$ with
$M_0+N\Delta>T$ suffices. After crossing, both growth rates strictly exceed
their human-only values at the realized stocks. Balanced-growth convergence
and the limiting regimes are outside this proof.

The [two-task test](../MathEconLibTest/Macroeconomics/GalorInnovation.lean)
has $T=2$, $A_0=2$, $M_0=1$ and $\Delta=1$, so crossing occurs by date 2.
Constant productivity illustrates the weaker monotonicity premise of this proof.

## Run the three clients

```sh
lake build MathEconLibTest.Macroeconomics.GalorMoav \
  MathEconLibTest.Macroeconomics.GalorBook \
  MathEconLibTest.Macroeconomics.GalorInnovation
```

The finite-Earth and energy examples on the parent branch are separate model
extensions. The examples here illustrate mathematical implications under
specified assumptions. Empirical calibration remains a separate exercise.
