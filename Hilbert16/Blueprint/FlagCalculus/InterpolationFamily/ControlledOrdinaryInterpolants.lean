import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `ControlledOrdinaryInterpolants`

One declaration of `Hilbert16.Blueprint.FlagCalculus.InterpolationFamily`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}

/-- Actual selected trial interpolants form an ordinary controlled family.
The common modulus bounds positive real jets at every point of every
test's full domain, rather than only at its interpolation anchor.
Source: 04-calculus.tex:751–786. -/
structure ControlledOrdinaryInterpolants {S : OrdinaryInterpolationScheme Q} {ι : Type}
    (I : OrdinaryInterpolationFamilyInput S ι) where
  selected : ∀ i, LowerJetInterpolant Q (I.datum i) S.scale (I.bumpScale i) S.constant
  family : ControlledFamily ι n b Q.derivativeOrder
  actual_test : ∀ i, family.test i = (selected i).test
  common_bound : family.commonBound = S.constant
  no_backgrounds : family.backgroundCount = 0
