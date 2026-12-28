import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `OrdinaryInterpolationFamilyInput`

One declaration of `Hilbert16.Blueprint.FlagCalculus.InterpolationFamily`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}

/-- A family has one fixed finite request and actual trial targets. The
smallness hypothesis is numerical at the anchors, with a common modulus;
it makes no assumption about return times of the interpolated tests.
Source: 04-calculus.tex:702–709,751–786,847–855. -/
structure OrdinaryInterpolationFamilyInput (S : OrdinaryInterpolationScheme Q) (ι : Type) where
  datum : ι → OrdinaryInterpolationDatum Q
  bumpScale : ι → ℝ
  bump_positive : ∀ i, 0 < bumpScale i
  bump_le : ∀ i, bumpScale i ≤ S.scale
  height_small : ∀ i, |(datum i).height| < S.radius
  amplitude_small : ∀ i, interpolationAmplitude (datum i) (bumpScale i) < S.radius
  small : VanishingModulus
  amplitude_bound : ∀ i,
    interpolationAmplitude (datum i) (bumpScale i) ≤ small.value (datum i).anchor
