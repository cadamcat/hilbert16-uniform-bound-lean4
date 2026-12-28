import Mathlib.Analysis.Complex.Trigonometric
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `interpolationPoint`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Interpolation`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {n : ℕ} {b : Space n}

def interpolationPoint {Q : OrdinaryInterpolationRequest n b}
    (D : OrdinaryInterpolationDatum Q) : ℂ :=
  (D.anchor : ℂ) + Complex.I * D.height
