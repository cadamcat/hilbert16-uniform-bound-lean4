import Hilbert16.AdditiveB.Library
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBLibrarySize
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `additive_b_retestable_library`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveLibraries`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

end Elimination

namespace Packages

open Elimination

/-- Construct the residual additive library from the actual fixed-side
transformation, balanced drift, common slow coefficients and canonical
word primitives. The initial inverse and finite charge flow keep the state
independent until substitution. The two-strip cutoff and power-accurate
infinite-anchor replacement are retired only at their prescribed indices.
Every output ambient jet has full packet data and exact old-leaf Taylor
descent on permitted retests. Input bounds are fixed before all requests.
Source: `06-additive.tex:1090–1434,1436–1748`;
`08-mixed.tex:1426–1469`. The amplitude, input and parameter bounds are
fixed fractions of the common and fast rooms (the smallest of the boxes they
must fit), with a constant depending only on the room data; the amplitude
bound is also such a fraction of the lateral aperture `tilt`, a polygon
constant fixed before the amplitudes, so that the action rotates the outer
endpoint by less than that aperture, and of
`P.ordinaryRadius / T.stateRadius * A.formal.fastRadius`, so that the
pure-left initial inverse stays inside the merged state/parameter rooms of
`A.formal` and `P`; the threshold may depend on the model.
Source: `06-additive.tex:11–15,39–49,193–205,1160–1169`; `10-terminal.tex:76–80`. -/
theorem additive_b_retestable_library :
    ∃ κ : AdditiveBRoomData → ℝ, (∀ D, 0 < κ D) ∧ ∀ {S : AdditiveBSpec}
      {T : AdditiveBResidualTransformation S} {A : AdditiveBSlowCoefficientLibrary T}
      (P : AdditiveBCommonPrimitives A), ∃ B : AdditiveBLibrarySize P,
        κ (additiveBRoomData S) *
            min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
              (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) ≤ B.amplitude ∧
        κ (additiveBRoomData S) * P.ordinaryRadius ≤ B.inputRadius ∧
        κ (additiveBRoomData S) * P.ordinaryRadius ≤ B.parameterRadius ∧
        ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveBCertificate K S), B.Compatible C →
          Nonempty (RetestablePrimitiveLibrary (.additiveB S C)) := @_root_.Hilbert16.Blueprint.Packages.additive_b_retestable_library_proof
