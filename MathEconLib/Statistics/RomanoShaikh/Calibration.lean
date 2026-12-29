/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.Subsampling.Calibration

/-!
# Subsampling tools for identified-set inference

The application re-exports its statistical prerequisites. Other clients can
import the corresponding modules in `MathEconLib.Statistics.Subsampling` directly.
-/

public section

namespace MathEconLib.Statistics.RomanoShaikh

export Subsampling (Sample Root subsets_nonempty rootLaw rootLaw_apply blockCutoff exceedance
  penalty prob_blockCutoff_lt calibration_bound)

namespace Sample
export Subsampling.Sample (data block)
end Sample

end MathEconLib.Statistics.RomanoShaikh
