import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.AdditiveB.SlowCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `additive_b_slow_coefficients`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveResidualSlow`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

end Elimination

namespace Packages

open Elimination

/-- Extract common analytic Gevrey slow coefficients from the actual
additive residual transformation and balanced drift. The entire opposite
tail has weighted absolute coefficient bounds on one fixed fast radius;
state, profile and spatial room remain after every finite request. Exact
radial restrictions and their canonical infinite jets supply the normalized
primitive constructions, with state kept independent. The formal profile,
ordinary and fast rooms are fixed fractions of the rooms of the given
transformation, with a constant depending only on the room data.
Source: `06-additive.tex:11–15,285–316,410–430,416–726,735–741`. -/
theorem additive_b_slow_coefficients :
    ∃ κ : AdditiveBRoomData → ℝ, (∀ D, 0 < κ D) ∧ ∀ {S : AdditiveBSpec}
      (T : AdditiveBResidualTransformation S), ∃ A : AdditiveBSlowCoefficientLibrary T,
        κ (additiveBRoomData S) * T.profileRadius ≤ A.formal.profileRadius ∧
        κ (additiveBRoomData S) * min T.parameterRadius T.stateRadius ≤ A.formal.ordinaryRadius ∧
        κ (additiveBRoomData S) * T.fastRadius ≤ A.formal.fastRadius := @_root_.Hilbert16.Blueprint.Packages.additive_b_slow_coefficients_proof
