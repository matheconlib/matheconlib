/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.Primitives
public import MathEconLibExamples.Macroeconomics.GalorWeil.ResourceCore

/-!
# Conditional stability in the economy

The conditional resource law at a viable state of the joint economy.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828. [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

namespace MathEconLibExamples.Macroeconomics.GalorWeil

theorem resource_eq {P : Model} {s : State} (h : P.Regular) (v : viable P s) :
    (step P s).x = resource (P.h s.e s.g ^ P.α) (1 - P.α) P.c P.γ (need P s) s.x :=
  step_resources h v

end MathEconLibExamples.Macroeconomics.GalorWeil
