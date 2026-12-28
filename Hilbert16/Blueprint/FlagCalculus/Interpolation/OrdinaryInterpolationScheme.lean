import Mathlib.Analysis.Complex.Trigonometric
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `OrdinaryInterpolationScheme`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Interpolation`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {n : ℕ} {b : Space n}

/-- Fixed constants and a choice of the actual finite-bump interpolant for
every sufficiently small input. Constants precede anchors, trial targets,
and the broad bump scale. Source: 04-calculus.tex:695–786. -/
structure OrdinaryInterpolationScheme (Q : OrdinaryInterpolationRequest n b) where
  scale : ℝ
  scale_positive : 0 < scale
  pole_margin : 2 * scale * Q.width < Real.pi / 4
  radius : ℝ
  radius_positive : 0 < radius
  radius_small : radius < min (Q.width / 2) 1
  constant : ℝ
  constant_positive : 0 < constant
  interpolate : ∀ (D : OrdinaryInterpolationDatum Q) (c₀ : ℝ),
    0 < c₀ → c₀ ≤ scale → |D.height| < radius → interpolationAmplitude D c₀ < radius →
      LowerJetInterpolant Q D scale c₀ constant
