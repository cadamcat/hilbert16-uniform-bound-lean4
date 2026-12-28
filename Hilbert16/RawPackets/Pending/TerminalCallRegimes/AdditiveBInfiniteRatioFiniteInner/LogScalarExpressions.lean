import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OldLinearCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ClockAnalytic
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CutLogExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.LogClockValues
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPowerExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
/-! # Signed powers and reciprocals on the logarithmic cut graph

Every signed power is one fixed affine exponential in retained log
coordinates. Original independent coefficients remain linear factors.
Source: 10-terminal.tex:890–945; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Graphs

def cutLogOldCoordinate {a n : ℕ} (L : Space a →L[ℝ] Space n) (i : Fin n) :
    CallFreeTerminalExpression (a + 7) := cutLogOldExpression ((ContinuousLinearMap.proj i).comp L)

theorem cutLogOldCoordinate_eval {a n : ℕ} (L : Space a →L[ℝ] Space n) (i : Fin n)
    (z : Space (a + 7)) : (cutLogOldCoordinate L i).eval z = L (firstBlockCLM a 7 z) i :=
  cutLogOldExpression_eval _ _

def cutLogPowerExpression {a : ℕ} (i j : Fin 7) (r : ℚ) : CallFreeTerminalExpression (a + 7) :=
  terminalCoordinateRatioExponential (i.natAdd a) (j.natAdd a) r

def cutLogReciprocalExpression {a : ℕ} (i : Fin 7) : CallFreeTerminalExpression (a + 7) :=
  linearExponential 0 (-(ContinuousLinearMap.proj (i.natAdd a)))

theorem cutLogOldCoordinate_regular {a n : ℕ} (L : Space a →L[ℝ] Space n) (i : Fin n)
    (z : Space (a + 7)) : (cutLogOldCoordinate L i).RegularAt z := terminalLinearExpression_regular _ _

theorem cutLogPowerExpression_regular {a : ℕ} (i j : Fin 7) (r : ℚ) (z : Space (a + 7)) :
    (cutLogPowerExpression i j r).RegularAt z := trivial

theorem cutLogReciprocalExpression_regular {a : ℕ} (i : Fin 7) (z : Space (a + 7)) :
    (cutLogReciprocalExpression i).RegularAt z := trivial

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

theorem cutLogPowerExpression_value {k : ℕ} {T : ℝ} (hT : 0 < T)
    {x : Space a} (hx : x ∈ cutDomain C k T) (i j : Fin 7) (r : ℚ) :
    (cutLogPowerExpression i j r).eval (cutLogLift C k T x) =
      Real.rpow (cutClockValues C k T x i / cutClockValues C k T x j) (r : ℝ) := by
  rw [cutLogPowerExpression, terminalCoordinateRatioExponential_eval,
    cutLogLift_clock, cutLogLift_clock]
  have hi := cutClockValues_positive C hT hx i
  have hj := cutClockValues_positive C hT hx j
  rw [Real.rpow_eq_pow, Real.rpow_def_of_pos (div_pos hi hj), Real.log_div hi.ne' hj.ne']
  congr 1
  ring

theorem cutLogReciprocalExpression_value {k : ℕ} {T : ℝ} (hT : 0 < T)
    {x : Space a} (hx : x ∈ cutDomain C k T) (i : Fin 7) :
    (cutLogReciprocalExpression i).eval (cutLogLift C k T x) = (cutClockValues C k T x i)⁻¹ := by
  rw [cutLogReciprocalExpression, linearExponential_eval]
  simp only [zero_add, ContinuousLinearMap.neg_apply, ContinuousLinearMap.proj_apply,
    cutLogLift_clock, Real.exp_neg, Real.exp_log (cutClockValues_positive C hT hx i)]

end Hilbert16.RawPackets.AdditiveBActionNormalization
