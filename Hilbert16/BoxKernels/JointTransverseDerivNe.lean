import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.JointFderivStateSlice
import Hilbert16.BoxKernels.PowerFactorSlice
/-!
# Nonvanishing of the joint transverse derivative

At a joint endpoint point where the state-slice derivative is nonzero,
the joint transverse derivative in the state direction is nonzero: the
T2 identity rewrites the joint derivative as the slice derivative. The
framed margin supplies the slice hypothesis at a framed root point.
Source: 10-terminal.tex:199–218.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The joint transverse derivative is nonzero at a framed root point. -/
theorem joint_transverse_deriv_ne_zero
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a)
    (w₀ : Space (N.profiles.count + 1))
    (hmem : ((fun j => w₀ j.castSucc), w₀ (Fin.last N.profiles.count)) ∈
      powerFactorSlice N p)
    (hne : deriv (fun z => N.factor.value p (fun j => w₀ j.castSucc) z)
      (w₀ (Fin.last N.profiles.count)) ≠ 0) :
    (fun w : Space (N.profiles.count + 1) =>
      fderiv ℝ (fun u : Space (N.profiles.count + 1) =>
        N.factor.value p (fun j => u j.castSucc)
          (u (Fin.last N.profiles.count))) w
        (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
          Space (N.profiles.count + 1))) w₀ ≠ 0 := by
  show fderiv ℝ (fun u : Space (N.profiles.count + 1) =>
      N.factor.value p (fun j => u j.castSucc)
        (u (Fin.last N.profiles.count))) w₀
      (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
        Space (N.profiles.count + 1)) ≠ 0
  rw [jointFderiv_state_eq_slice_deriv N p w₀ hmem]
  exact hne

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.joint_transverse_deriv_ne_zero
