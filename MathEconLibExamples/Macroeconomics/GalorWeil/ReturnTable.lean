/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.ReturnEnclosure
import Mathlib.Tactic.NormNum

/-!
# Rational certificates for the historical trajectory

Outward rational enclosures for the exact Galor–Weil recursion.
Each income certificate uses the square identity. Each edge checks
innovation, optimal fertility, resource dilution and cohort accounting.
No external arithmetic or numerical trajectory is trusted.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828. [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Historical

def history (t : ℕ) := path P start t
theorem advance (t : ℕ) : history (t + 1) = step P (history t) := path_step _ _ _

def b0 : Box :=
  ⟨(44500723589 / 125000000000), (3560057887121 / 10000000000000),
   (19048318750117 / 10000000000000), (9524159375059 / 5000000000000),
   (41 / 100), (41 / 100)⟩
def b1 : Box :=
  ⟨(44500723589 / 125000000000), (3560057887121 / 10000000000000),
   (19048318750081 / 10000000000000), (19048318750141 / 10000000000000),
   (5559623733713 / 10000000000000), (555962373373 / 1000000000000)⟩
def b2 : Box :=
  ⟨(945519282477 / 2000000000000), (4727596412399 / 10000000000000),
   (10344201817501 / 5000000000000), (2586050454453 / 1250000000000),
   (3769440982929 / 5000000000000), (7538881966077 / 10000000000000)⟩
def b3 : Box :=
  ⟨(623573048953 / 1000000000000), (623573048971 / 1000000000000),
   (453575630101 / 250000000000), (1814302520783 / 1000000000000),
   (1395712776401 / 1000000000000), (348928194169 / 250000000000)⟩
def b4 : Box :=
  ⟨(10606105991 / 10000000000), (5303052997 / 5000000000),
   (2478092269999 / 10000000000), (1239046328279 / 5000000000),
   (210564011 / 10000000000), (42112809 / 2000000000)⟩
def b5 : Box :=
  ⟨(159266467 / 250000000), (5096527 / 8000000),
   (1531442103 / 62500000), (3062884697 / 125000000),
   (43576989 / 125000000), (348615969 / 1000000000)⟩
def b6 : Box :=
  ⟨(30541871 / 100000000), (30541877 / 100000000),
   (3111803 / 1562500), (199155441 / 100000000),
   (279959703 / 50000000), (111983903 / 20000000)⟩
def b7 : Box :=
  ⟨(1735403 / 625000), (27766451 / 10000000),
   (25019051 / 5000000), (12509549 / 2500000),
   (42081599 / 5000000), (5260209 / 625000)⟩
def b8 : Box :=
  ⟨(13264431 / 1000000), (3316109 / 250000),
   (3084139 / 200000), (7710379 / 500000),
   (19477929 / 500000), (38955997 / 1000000)⟩
def b9 : Box :=
  ⟨(28997 / 1250), (231977 / 10000),
   (97601 / 2000), (488011 / 10000),
   (119147 / 400), (744673 / 2500)⟩

theorem inside0 : Inside b0 (history 0) := by
  change Inside b0 start
  norm_num [Inside, b0, start, Return.E, max_def]

theorem income0 : CheckIncome b0
    (2663618243603 / 2500000000000) (5327236487207 / 5000000000000) := by
  norm_num [CheckIncome, b0, quality, max_def]

theorem edge0 : CheckStep b0 b1
    (2663618243603 / 2500000000000) (5327236487207 / 5000000000000)
    (2712011577421 / 2000000000000) (2712011577429 / 2000000000000) := by
  norm_num [CheckStep, b0, b1, G, Return.E, time, cost, P, min_def, max_def]

theorem inside1 : Inside b1 (history 1) := by
  rw [show history 1 = step P (history 0) from advance 0]
  exact (check_step inside0 income0 edge0).1

theorem income1 : CheckIncome b1
    (5327236487201 / 5000000000000) (532723648721 / 500000000000) := by
  norm_num [CheckIncome, b1, quality, max_def]

theorem edge1 : CheckStep b1 b2
    (5327236487201 / 5000000000000) (532723648721 / 500000000000)
    (1356005788691 / 1000000000000) (13560057887261 / 10000000000000) := by
  norm_num [CheckStep, b1, b2, G, Return.E, time, cost, P, min_def, max_def]

theorem inside2 : Inside b2 (history 2) := by
  rw [show history 2 = step P (history 1) from advance 1]
  exact (check_step inside1 income1 edge1).1

theorem income2 : CheckIncome b2
    (218308738989 / 200000000000) (10915436949617 / 10000000000000) := by
  norm_num [CheckIncome, b2, quality, max_def]

theorem edge2 : CheckStep b2 b3
    (218308738989 / 200000000000) (10915436949617 / 10000000000000)
    (9256762360269 / 5000000000000) (18513524723633 / 10000000000000) := by
  norm_num [CheckStep, b2, b3, G, Return.E, time, cost, P, min_def, max_def]

theorem inside3 : Inside b3 (history 3) := by
  rw [show history 3 = step P (history 2) from advance 2]
  exact (check_step inside2 income2 edge2).1

theorem income3 : CheckIncome b3
    (1000694100273 / 1000000000000) (1000694100381 / 1000000000000) := by
  norm_num [CheckIncome, b3, quality, max_def]

theorem edge3 : CheckStep b3 b4
    (1000694100273 / 1000000000000) (1000694100381 / 1000000000000)
    (15086485951 / 1000000000000) (15086488299 / 1000000000000) := by
  norm_num [CheckStep, b3, b4, G, Return.E, time, cost, P, min_def, max_def]

theorem inside4 : Inside b4 (history 4) := by
  rw [show history 4 = step P (history 3) from advance 3]
  exact (check_step inside3 income3 edge3).1

theorem income4 : CheckIncome b4
    (111312449213 / 10000000000) (13914057237 / 1250000000) := by
  norm_num [CheckIncome, b4, quality, max_def]

theorem edge4 : CheckStep b4 b5
    (111312449213 / 10000000000) (13914057237 / 1250000000)
    (165562913907 / 10000000000) (41390728477 / 2500000000) := by
  norm_num [CheckStep, b4, b5, G, Return.E, time, cost, P, min_def, max_def]

theorem inside5 : Inside b5 (history 5) := by
  rw [show history 5 = step P (history 4) from advance 4]
  exact (check_step inside4 income4 edge4).1

theorem income5 : CheckIncome b5
    (734141361 / 200000000) (3670707103 / 1000000000) := by
  norm_num [CheckIncome, b5, quality, max_def]

theorem edge5 : CheckStep b5 b6
    (734141361 / 200000000) (3670707103 / 1000000000)
    (16061211979 / 1000000000) (4015303117 / 250000000) := by
  norm_num [CheckStep, b5, b6, G, Return.E, time, cost, P, min_def, max_def]

theorem inside6 : Inside b6 (history 6) := by
  rw [show history 6 = step P (history 5) from advance 5]
  exact (check_step inside5 income5 edge5).1

theorem income6 : CheckIncome b6
    (109773569 / 100000000) (21954717 / 20000000) := by
  norm_num [CheckIncome, b6, quality, max_def]

theorem edge6 : CheckStep b6 b7
    (109773569 / 100000000) (21954717 / 20000000)
    (75156529 / 50000000) (18789161 / 12500000) := by
  norm_num [CheckStep, b6, b7, G, Return.E, time, cost, P, min_def, max_def]

theorem inside7 : Inside b7 (history 7) := by
  rw [show history 7 = step P (history 6) from advance 6]
  exact (check_step inside6 income6 edge6).1

theorem income7 : CheckIncome b7
    (15817411 / 10000000) (15817427 / 10000000) := by
  norm_num [CheckIncome, b7, quality, max_def]

theorem edge7 : CheckStep b7 b8
    (15817411 / 10000000) (15817427 / 10000000)
    (2892881 / 625000) (46286179 / 10000000) := by
  norm_num [CheckStep, b7, b8, G, Return.E, time, cost, P, min_def, max_def]

theorem inside8 : Inside b8 (history 8) := by
  rw [show history 8 = step P (history 7) from advance 7]
  exact (check_step inside7 income7 edge7).1

theorem income8 : CheckIncome b8
    (2776751 / 1000000) (2776757 / 1000000) := by
  norm_num [CheckIncome, b8, quality, max_def]

theorem edge8 : CheckStep b8 b9
    (2776751 / 1000000) (2776757 / 1000000)
    (1529257 / 200000) (3823149 / 500000) := by
  norm_num [CheckStep, b8, b9, G, Return.E, time, cost, P, min_def, max_def]

theorem inside9 : Inside b9 (history 9) := by
  rw [show history 9 = step P (history 8) from advance 8]
  exact (check_step inside8 income8 edge8).1

theorem income9 : CheckIncome b9
    (12349 / 2500) (49397 / 10000) := by
  norm_num [CheckIncome, b9, quality, max_def]

end MathEconLibExamples.Macroeconomics.GalorWeil.Historical
end
