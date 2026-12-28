import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.BoundedLogPassage
import Hilbert16.BoxKernels.GermScaledField
import Hilbert16.BoxKernels.ParameterPassage
import Hilbert16.BoxKernels.ScaledBranch
import Hilbert16.Challenge
/-!
# Transfer gap on the zero-mismatch set

The scale-free kernel reads its input from the last coordinate of the packed
argument. That coordinate is the proposed left chart state, so the input
hypothesis of the zero-mismatch transfer holds at every proposed endpoint.
Nearby zeros of the mismatch therefore have transfer equal to the proposed
right chart state.
Source: 10-terminal.tex:160–173,764–844.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Scale-free argument packed from the proposed endpoints of a chart. -/
def endpointScaledArgument {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a) (y : Space 4) :
    Space ((N.factor.ordinaryCount + (N.profiles.count + 2)) + 1) :=
  scaledPassageArgument (n := N.factor.ordinaryCount) (r := N.profiles.count)
    (N.factor.ordinary p) (fun j => N.profiles.coefficient j p)
    (fun j => (N.profiles.clockPower j : ℝ)) (N.amplitude p)
    (Real.log (P.coordinate (Fin.append p (planeCoordinates (leftEndpoint y)))).1)
    (Real.log (P.coordinate (Fin.append p (planeCoordinates (rightEndpoint y)))).1)
    (P.coordinate (Fin.append p (planeCoordinates (leftEndpoint y)))).2

/-- A last-coordinate kernel input reproduces the proposed left chart state. -/
theorem endpoint_scaled_input {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a) (y : Space 4)
    (K : ScalarKernel ((N.factor.ordinaryCount + (N.profiles.count + 2)) + 1))
    (hinput : K.input = fun q =>
      q (Fin.last (N.factor.ordinaryCount + (N.profiles.count + 2)))) :
    K.input (endpointScaledArgument N p y) =
      (P.coordinate (Fin.append p (planeCoordinates (leftEndpoint y)))).2 := by
  rw [hinput]
  simp [endpointScaledArgument, scaledPassageArgument]

/-- On a neighborhood where the packed argument stays in the kernel domain
and the flow stays in the scalar region, every zero of the mismatch has
transfer equal to the proposed right chart state. -/
theorem germ_endpoint_transfer_gap_vanish {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (hpow : N.clockPower = 0) (p : Space a)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    (hp : A.field p = V) {x : Space 4}
    (K : ScalarKernel ((N.factor.ordinaryCount + (N.profiles.count + 2)) + 1))
    (hfield : K.field = scaledPassageKernelField (n := N.factor.ordinaryCount)
      (r := N.profiles.count) (fun j => (N.profiles.clockPower j : ℝ))
      (fun Y => N.factor.field.realValue
        (parameterFactorPoint (n := N.factor.ordinaryCount) (r := N.profiles.count)
          Y.1 Y.2.1 Y.2.2)))
    (hinput : K.input = fun q =>
      q (Fin.last (N.factor.ordinaryCount + (N.profiles.count + 2))))
    (hnear : ∀ᶠ y in 𝓝 x,
      y ∈ G.room ∧
        (∀ t ∈ Icc (0 : ℝ) (G.time y),
          Fin.append p (planeCoordinates (G.flow y t)) ∈ P.region) ∧
        endpointScaledArgument N p y ∈ K.domain) :
    ∀ᶠ y in 𝓝 x, G.mismatch y = 0 →
      K.transfer (endpointScaledArgument N p y) =
        (P.coordinate (Fin.append p (planeCoordinates (rightEndpoint y)))).2 := by
  filter_upwards [hnear] with y hy hmiss
  exact germ_zero_mismatch_transfer_eq_right N hpow p G hp hy.1 hmiss hy.2.1 K
    hy.2.2 hfield (endpoint_scaled_input N p y K hinput)

#print axioms endpoint_scaled_input
#print axioms germ_endpoint_transfer_gap_vanish

end Hilbert16.BoxKernels
