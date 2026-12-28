import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.JointFactorPiAnalytic
import Hilbert16.BoxKernels.JointFderivStateSlice
import Hilbert16.BoxKernels.PowerFactorSlice
import Hilbert16.TerminalModels.MovingRootLinearization
import Hilbert16.TerminalModels.StateEuler
/-!
# Joint moving-root linearizer at a framed root point

At a joint endpoint point where the factor vanishes with nonvanishing
transverse derivative, the moving-root linearizer yields an analytic root
and linearizer on joint space. The root ignores the clock slot, so it is
effectively a profile function. This is the transverse program's
linearizer call.
Source: 10-terminal.tex:199–218.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The joint linearizer at a framed root point. -/
theorem joint_moving_root_linearizer
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a)
    (w₀ : Space (N.profiles.count + 1))
    (hmem : ((fun j => w₀ j.castSucc), w₀ (Fin.last N.profiles.count)) ∈
      powerFactorSlice N p)
    (hzero : N.factor.value p (fun j => w₀ j.castSucc)
      (w₀ (Fin.last N.profiles.count)) = 0)
    (hne : deriv (fun z => N.factor.value p (fun j => w₀ j.castSucc) z)
      (w₀ (Fin.last N.profiles.count)) ≠ 0) :
    ∃ root ψ : Space (N.profiles.count + 1) → ℝ,
      AnalyticAt ℝ root w₀ ∧ AnalyticAt ℝ ψ w₀ ∧
      root w₀ = w₀ (Fin.last N.profiles.count) ∧
      (∀ x, root (zeroState (Fin.last N.profiles.count) x) = root x) ∧
      (∀ x, ψ x = 0 ↔ x (Fin.last N.profiles.count) = root x) ∧
      ∀ᶠ x in 𝓝 w₀,
        (fun w : Space (N.profiles.count + 1) =>
          N.factor.value p (fun j => w j.castSucc)
            (w (Fin.last N.profiles.count)))
          (Function.update x (Fin.last N.profiles.count) (root x)) = 0 ∧
        fderiv ℝ ψ x (Pi.single (Fin.last N.profiles.count) 1) *
          (fun w : Space (N.profiles.count + 1) =>
            N.factor.value p (fun j => w j.castSucc)
              (w (Fin.last N.profiles.count))) x =
          fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
            N.factor.value p (fun j => w j.castSucc)
              (w (Fin.last N.profiles.count)))
            (Function.update x (Fin.last N.profiles.count) (root x))
            (Pi.single (Fin.last N.profiles.count) 1) * ψ x ∧
        fderiv ℝ ψ x (Pi.single (Fin.last N.profiles.count) 1) ≠ 0 ∧
        (x (Fin.last N.profiles.count) = root x →
          fderiv ℝ ψ x (Pi.single (Fin.last N.profiles.count) 1) = 1) := by
  have hf : AnalyticAt ℝ (fun w : Space (N.profiles.count + 1) =>
      N.factor.value p (fun j => w j.castSucc)
        (w (Fin.last N.profiles.count))) w₀ :=
    jointFactor_pi_analytic N p w₀ hmem
  have hT2 := jointFderiv_state_eq_slice_deriv N p w₀ hmem
  have hsimple : fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
      N.factor.value p (fun j => w j.castSucc)
        (w (Fin.last N.profiles.count))) w₀
      (Pi.single (Fin.last N.profiles.count) 1) ≠ 0 := by
    rw [hT2]
    exact hne
  have hfc : (fun w : Space (N.profiles.count + 1) =>
      N.factor.value p (fun j => w j.castSucc)
        (w (Fin.last N.profiles.count))) w₀ = 0 :=
    hzero
  exact analytic_moving_root_linearization _
    (Fin.last N.profiles.count) w₀ hf hfc hsimple

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.joint_moving_root_linearizer
