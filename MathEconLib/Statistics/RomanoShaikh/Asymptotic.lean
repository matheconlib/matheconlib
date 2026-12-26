/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.RomanoShaikh.Calibration
public import MathEconLib.Statistics.RomanoShaikh.Threshold
public import MathEconLib.Statistics.Subsampling.Asymptotic

/-!
# Subsampling tools for identified-set inference

The application re-exports its statistical prerequisites. Other clients can
import the corresponding modules in `MathEconLib.Statistics.Subsampling` directly.
-/

public section

namespace MathEconLib.Statistics.RomanoShaikh

export Subsampling (BlockRate penalty_tendsto_zero pointwise_calibration uniform_calibration)

end MathEconLib.Statistics.RomanoShaikh
