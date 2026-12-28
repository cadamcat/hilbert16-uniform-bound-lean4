import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.BoundedLogPassage
import Hilbert16.BoxKernels.ParameterPassage
import Hilbert16.Challenge
/-!
# Endpoint branch of a scale-free passage

A proposed passage stores its ordinary factor arguments, the profile at the
initial clock, the logarithmic length, the slope, and the input chart state.
The absolute clock enters only through that initial profile. At the endpoints
of a zero-power nozero subarc this branch is the reference argument whose
transfer is the final chart state.
Source: 10-terminal.tex:160–173,190–195.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels
open Set

variable {n r : ℕ}

/-- Scale-free kernel argument packed from endpoint clock data. -/
def scaledPassageArgument (ordinary0 : Space n) (c : Space r) (exponent : Fin r → ℝ)
    (amplitude u v zIn : ℝ) : Space ((n + (r + 2)) + 1) :=
  Fin.snoc (Fin.append ordinary0
    (Fin.snoc (Fin.snoc (fun j => c j * Real.exp (exponent j * u)) (v - u))
      (amplitude * (v - u)))) zIn

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The endpoint branch of a zero-power nozero subarc is the reference
argument of its scale-free ordinary kernel, and the transfer there is the
final chart state. -/
theorem exists_subarc_scaled_transfer
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (hpow : N.clockPower = 0)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (subarc : ScalarSubarc P V curve start finish) :
    let n := N.factor.ordinaryCount
    let r := N.profiles.count
    let point : ℝ → Space (a + 2) :=
      fun s => Fin.append (A.parameter V) (planeCoordinates (curve s))
    let τ : ℝ → ℝ := fun s => (P.coordinate (point s)).1
    let z : ℝ → ℝ := fun s => (P.coordinate (point s)).2
    let u : ℝ := Real.log (τ start)
    let v : ℝ := Real.log (τ finish)
    let c : Space r := fun j => N.profiles.coefficient j (A.parameter V)
    let exponent : Fin r → ℝ := fun j => (N.profiles.clockPower j : ℝ)
    let argument :=
      scaledPassageArgument (n := n) (r := r) (N.factor.ordinary (A.parameter V)) c exponent
        (N.amplitude (A.parameter V)) u v (z start)
    ∃ (K : ScalarKernel ((n + (r + 2)) + 1)) (_E : OrdinaryKernelExtension K),
      argument ∈ K.domain ∧
      K.kind = KernelKind.ordinary ∧
      K.transfer argument = z finish ∧
      K.field = scaledPassageKernelField (n := n) (r := r) exponent
        (fun Y => N.factor.field.realValue
          (parameterFactorPoint (n := n) (r := r) Y.1 Y.2.1 Y.2.2)) := by
  obtain ⟨center, ρ, K, E, hρ, hcenter, hmem, hkind, htransfer, hfield⟩ :=
    exists_bounded_log_passage_kernel N hpow subarc
  have harg :
      scaledPassageArgument (N.factor.ordinary (A.parameter V))
        (fun j => N.profiles.coefficient j (A.parameter V))
        (fun j => (N.profiles.clockPower j : ℝ))
        (N.amplitude (A.parameter V))
        (Real.log (P.coordinate
          (Fin.append (A.parameter V) (planeCoordinates (curve start)))).1)
        (Real.log (P.coordinate
          (Fin.append (A.parameter V) (planeCoordinates (curve finish)))).1)
        (P.coordinate (Fin.append (A.parameter V) (planeCoordinates (curve start)))).2
        = center := by
    rw [hcenter]
    rfl
  refine ⟨K, E, ?_, hkind, ?_, hfield⟩
  · simpa [harg] using hmem
  · simpa [harg] using htransfer

#print axioms exists_subarc_scaled_transfer

end Hilbert16.BoxKernels
