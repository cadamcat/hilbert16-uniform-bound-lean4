import Mathlib.Analysis.Complex.Trigonometric
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationJetSize
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `interpolationAmplitude`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Interpolation`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {n : ℕ} {b : Space n}

/-- The numerical smallness paid by the offset bump, positive input jets
and final target corrections. Source: 04-calculus.tex:741–745,765–780. -/
def interpolationAmplitude {Q : OrdinaryInterpolationRequest n b}
    (D : OrdinaryInterpolationDatum Q) (c₀ : ℝ) : ℝ :=
  c₀ * ‖D.jet 0 - b‖ + interpolationJetSize D +
    (1 + Q.targetError) * |D.height| ^ (Q.errorOrder - Q.lowerOrder - 2)
