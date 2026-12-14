/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Quistorff
-/
module

public import MathEconLib.IndexNumber.Bilateral
public import MathEconLib.RevealedPreference.Basic

/-!
# Bilateral indices on revealed-preference data

This module adapts the finite-goods index formulas to pairs of observations in
`RevealedPreference.Dataset`. The index-number definitions themselves remain independent of
the dataset's strictly-positive-price convention.
-/

@[expose] public section

set_option autoImplicit false

namespace MathEconLib.RevealedPreference.Dataset

open MathEconLib.IndexNumber

variable {L : ℕ} {T : Type*}

/-- Laspeyres price index from observation `s` to observation `t`. -/
noncomputable def priceLaspeyres (D : RevealedPreference.Dataset L T) (s t : T) : ℝ :=
  IndexNumber.priceLaspeyres (D.price s) (D.price t) (D.choice s) (D.choice t)

/-- Paasche price index from observation `s` to observation `t`. -/
noncomputable def pricePaasche (D : RevealedPreference.Dataset L T) (s t : T) : ℝ :=
  IndexNumber.pricePaasche (D.price s) (D.price t) (D.choice s) (D.choice t)

/-- Fisher price index from observation `s` to observation `t`. -/
noncomputable def priceFisher (D : RevealedPreference.Dataset L T) (s t : T) : ℝ :=
  IndexNumber.priceFisher (D.price s) (D.price t) (D.choice s) (D.choice t)

/-- Laspeyres quantity index from observation `s` to observation `t`. -/
noncomputable def quantityLaspeyres (D : RevealedPreference.Dataset L T) (s t : T) : ℝ :=
  IndexNumber.quantityLaspeyres (D.price s) (D.price t) (D.choice s) (D.choice t)

/-- Paasche quantity index from observation `s` to observation `t`. -/
noncomputable def quantityPaasche (D : RevealedPreference.Dataset L T) (s t : T) : ℝ :=
  IndexNumber.quantityPaasche (D.price s) (D.price t) (D.choice s) (D.choice t)

/-- Fisher quantity index from observation `s` to observation `t`. -/
noncomputable def quantityFisher (D : RevealedPreference.Dataset L T) (s t : T) : ℝ :=
  IndexNumber.quantityFisher (D.price s) (D.price t) (D.choice s) (D.choice t)

end MathEconLib.RevealedPreference.Dataset
