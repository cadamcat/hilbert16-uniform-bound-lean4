import Mathlib.Analysis.Complex.Trigonometric
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `interpolationJetSize`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Interpolation`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {n : ℕ} {b : Space n}

def interpolationJetSize {Q : OrdinaryInterpolationRequest n b}
    (D : OrdinaryInterpolationDatum Q) : ℝ :=
  ∑ a ∈ Finset.range (Q.matchOrder + 1), if a = 0 then 0 else ‖D.jet a‖
