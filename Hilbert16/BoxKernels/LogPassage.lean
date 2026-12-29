import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.TerminalModels.AnalyticKernels
import Hilbert16.Flows.Basic
import Hilbert16.TerminalModels.ScalarDependence
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
/-!
# Ordinary kernel along a logarithmic clock segment

On a proposed passage the normalized nozero field is `z_s = b f(X(s), z)`,
where the pure-time profile moves with the affine logarithmic clock
`X_j(s) = c_j exp(r_j ((1 - s) u + s v))`. The coefficient `b`, the profile
coefficients and the two endpoint logarithms are independent arguments.
At `b = 0` every constant state is a solution, including the equal-endpoint
clock `u = v`. Analytic dependence supplies an ordinary extension on a ball
about that reference point.
Source: 10-terminal.tex:160–173,190–195.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Set Metric Filter
open scoped Topology

variable {r : ℕ}

/-- Profile coefficients occupy the first block of a passage parameter. -/
def passageCoeff (p : Space (r + 3)) : Space r :=
  fun j => p j.castSucc.castSucc.castSucc

/-- The normalized coefficient `b` follows the profile coefficients. -/
def passageSlope (p : Space (r + 3)) : ℝ :=
  p (Fin.last r).castSucc.castSucc

/-- The proposed initial logarithm follows the coefficient `b`. -/
def passageStart (p : Space (r + 3)) : ℝ :=
  p (Fin.last (r + 1)).castSucc

/-- The proposed final logarithm is the last parameter coordinate. -/
def passageFinish (p : Space (r + 3)) : ℝ :=
  p (Fin.last (r + 2))

@[simp] theorem passageCoeff_snoc (c : Space r) (b u v : ℝ) (j : Fin r) :
    passageCoeff (Fin.snoc (Fin.snoc (Fin.snoc c b) u) v) j = c j := by
  simp [passageCoeff, Fin.snoc_castSucc]

@[simp] theorem passageSlope_snoc (c : Space r) (b u v : ℝ) :
    passageSlope (Fin.snoc (Fin.snoc (Fin.snoc c b) u) v) = b := by
  simp [passageSlope, Fin.snoc_castSucc, Fin.snoc_last]

@[simp] theorem passageStart_snoc (c : Space r) (b u v : ℝ) :
    passageStart (Fin.snoc (Fin.snoc (Fin.snoc c b) u) v) = u := by
  simp [passageStart, Fin.snoc_castSucc, Fin.snoc_last]

@[simp] theorem passageFinish_snoc (c : Space r) (b u v : ℝ) :
    passageFinish (Fin.snoc (Fin.snoc (Fin.snoc c b) u) v) = v := by
  simp [passageFinish, Fin.snoc_last]

end Hilbert16.BoxKernels
