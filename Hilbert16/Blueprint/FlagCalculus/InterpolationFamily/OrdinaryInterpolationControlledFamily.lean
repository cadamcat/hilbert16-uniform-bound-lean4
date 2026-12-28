import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.InterpolationFamily

/-!
# `ordinary_interpolation_controlled_family`

One declaration of `Hilbert16.Blueprint.FlagCalculus.InterpolationFamily`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}

namespace Packages

/-- Use the uniform inverse of the finite jet matrix and the translated
bumps' derivative envelopes to obtain a single vanishing modulus on the
full forward domains. Far anchors use the supplied small input modulus;
earlier anchors use decay of tanh derivatives and of the broad bump.
No common return time to a smaller ordinary room is concluded.
Source: 04-calculus.tex:751–786. -/
theorem ordinary_interpolation_controlled_family (S : OrdinaryInterpolationScheme Q)
    {ι : Type} (I : OrdinaryInterpolationFamilyInput S ι) :
    Nonempty (ControlledOrdinaryInterpolants I) := _root_.Hilbert16.Blueprint.Packages.ordinary_interpolation_controlled_family_proof ..
