import Hilbert16.AdditiveA.Library
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveALibrarySize
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.Compatible
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `additive_a_retestable_library`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveLibraries`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

end Elimination

namespace Packages

open Elimination

/-- Construct the damped additive library from the actual graph, fiber,
slow coefficients and common canonical primitives. Fixed input bounds
precede every kernel certificate and every packet request. Finite charge
extraction and prescribed anchor/optimal-order retirement give full actual
packets for all independent ambient jets. The returned library identifies
each retested leaf with finite Taylor extraction of the already extracted
source leaves, separately for both selected lateral determinations.
Source: `06-additive.tex:1065–1089,1173–1434,1436–1748`;
`08-mixed.tex:1426–1469`. The amplitude and parameter bounds are fixed
fractions of the common and fiber rooms (the smallest of the boxes they must
fit), with a constant depending only on the room data; the amplitude bound is
also such a fraction of the lateral aperture `tilt`, a polygon constant fixed
before the amplitudes, so that the action rotates the outer endpoint by less
than that aperture; the threshold may depend on the model.
Source: `06-additive.tex:11–15,140–146,193–205`; `10-terminal.tex:76–80`. -/
theorem additive_a_retestable_library :
    ∃ κ : AdditiveARoomData → ℝ, (∀ D, 0 < κ D) ∧ ∀ {S : AdditiveASpec}
      {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
      (P : AdditiveACommonPrimitives A), ∃ B : AdditiveALibrarySize P,
        κ (additiveARoomData S) *
            min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt ≤ B.amplitude ∧
        κ (additiveARoomData S) * P.parameterRadius ≤ B.parameterRadius ∧
        ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveACertificate K S), B.Compatible C →
          Nonempty (RetestablePrimitiveLibrary (.additiveA S C)) := @_root_.Hilbert16.Blueprint.Packages.additive_a_retestable_library_proof
