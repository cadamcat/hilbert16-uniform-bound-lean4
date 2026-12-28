import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OldLinearCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.BoundaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.ClockExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CompositionArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CutClocks
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
/-! # Finite powers and affine action exponentials

Signed powers are fixed affine exponentials in the retained logarithms.
Action decay factors use independent cut coordinates before their ties.
Source: 10-terminal.tex:890–945; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Graphs

def largeInnerOldCoordinate {a n : ℕ} (L : Space a →L[ℝ] Space n) (i : Fin n) :
    CallFreeTerminalExpression (a + 8) := largeInnerClockOldExpression ((ContinuousLinearMap.proj i).comp L)

theorem largeInnerOldCoordinate_eval {a n : ℕ} (L : Space a →L[ℝ] Space n)
    (i : Fin n) (z : Space (a + 8)) :
    (largeInnerOldCoordinate L i).eval z = L (firstBlockCLM a 8 z) i :=
  largeInnerClockOldExpression_eval _ _

def largeInnerBoundaryPower {a : ℕ} (c : ℝ) (i j : Fin 6) (r : ℚ) :
    CallFreeTerminalExpression (a + 8) :=
  linearExponential ((r : ℝ) * largeInnerBoundaryLogConstant c i)
    ((r : ℝ) • ((ContinuousLinearMap.proj (((largeInnerBoundaryLogSlot i).natAdd 2).natAdd a) :
      Space (a + 8) →L[ℝ] ℝ) -
      ContinuousLinearMap.proj ((j.natAdd 2).natAdd a)))

def largeInnerBoundaryReciprocal {a : ℕ} (c : ℝ) (j : Fin 6) :
    CallFreeTerminalExpression (a + 8) :=
  linearExponential (-largeInnerBoundaryLogConstant c j)
    (-ContinuousLinearMap.proj (((largeInnerBoundaryLogSlot j).natAdd 2).natAdd a))

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

def largeInnerBoundaryExpression (T : ℝ) (j : Fin 6) : CallFreeTerminalExpression (a + 8) :=
  .add (.constant (largeInnerBoundaryConstant T j)) (terminalLinearExpression (largeInnerBoundaryLinear C j))

def largeInnerLengthExpression (T : ℝ) (j : Fin 5) : CallFreeTerminalExpression (a + 8) :=
  .add (largeInnerBoundaryExpression C T j.succ)
    (.mul (.constant (-1)) (largeInnerBoundaryExpression C T j.castSucc))

def largeInnerDecayExpression (T : ℝ) (j : Fin 6) (r : ℝ) : CallFreeTerminalExpression (a + 8) :=
  linearExponential (r * largeInnerBoundaryConstant T j) (r • largeInnerBoundaryLinear C j)

def largeInnerTailExpression (T : ℝ) (j : Fin 6) (r : ℝ) : CallFreeTerminalExpression (a + 8) :=
  linearExponential (-r * largeInnerBoundaryConstant T j)
    (r • ((outerMap C - innerMap C).comp (firstBlockCLM a 8) - largeInnerBoundaryLinear C j))

theorem largeInnerBoundaryPower_value {c T : ℝ} (hc : 1 < c) (hT : 0 < T)
    {x : Space a} (hx : x ∈ fivePieceClockDomain C c T) (i j : Fin 6) (r : ℚ) :
    (largeInnerBoundaryPower c i j r).eval (largeInnerGraphLift C c T x) =
      Real.rpow (additiveBActionPoint C x (largeInnerBoundary C c T x i) /
        largeInnerLogValues C c T x j) (r : ℝ) := by
  have hi := action_point_positive C hx.1 (largeInnerBoundary_nonneg C hT hx i)
  have hj := largeInnerLogValues_positive C hT hx j
  rw [largeInnerBoundaryPower, linearExponential_eval]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, largeInnerGraphLift_log]
  rw [Real.rpow_eq_pow, Real.rpow_def_of_pos (div_pos hi hj), Real.log_div hi.ne' hj.ne',
    largeInnerBoundary_log C hc hx]
  congr 1
  ring

theorem largeInnerBoundaryReciprocal_value {c T : ℝ} (hc : 1 < c) (hT : 0 < T)
    {x : Space a} (hx : x ∈ fivePieceClockDomain C c T) (j : Fin 6) :
    (largeInnerBoundaryReciprocal c j).eval (largeInnerGraphLift C c T x) =
      (additiveBActionPoint C x (largeInnerBoundary C c T x j))⁻¹ := by
  rw [largeInnerBoundaryReciprocal, linearExponential_eval]
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.proj_apply, largeInnerGraphLift_log]
  rw [show -largeInnerBoundaryLogConstant c j + -
      Real.log (largeInnerLogValues C c T x (largeInnerBoundaryLogSlot j)) =
      -Real.log (additiveBActionPoint C x (largeInnerBoundary C c T x j)) by
    rw [largeInnerBoundary_log C hc hx]; ring]
  rw [Real.exp_neg, Real.exp_log (action_point_positive C hx.1 (largeInnerBoundary_nonneg C hT hx j))]

theorem largeInnerBoundaryExpression_value (c T : ℝ) (x : Space a) (j : Fin 6) :
    (largeInnerBoundaryExpression C T j).eval (largeInnerGraphLift C c T x) = largeInnerBoundary C c T x j := by
  rw [largeInnerBoundary_affine]
  simp [largeInnerBoundaryExpression, TerminalExpression.eval, terminalLinearExpression_eval]

theorem largeInnerLengthExpression_value (c T : ℝ) (x : Space a) (j : Fin 5) :
    (largeInnerLengthExpression C T j).eval (largeInnerGraphLift C c T x) = largeInnerPieceLength C c T x j := by
  simp [largeInnerLengthExpression, TerminalExpression.eval, largeInnerBoundaryExpression_value,
    largeInnerPieceLength, sub_eq_add_neg]

theorem largeInnerDecayExpression_value (c T : ℝ) (x : Space a) (j : Fin 6) (r : ℝ) :
    (largeInnerDecayExpression C T j r).eval (largeInnerGraphLift C c T x) =
      Real.exp (r * largeInnerBoundary C c T x j) := by
  rw [largeInnerDecayExpression, linearExponential_eval, largeInnerBoundary_affine]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  congr 1
  ring

theorem largeInnerTailExpression_value (c T : ℝ) (x : Space a) (j : Fin 6) (r : ℝ) :
    (largeInnerTailExpression C T j r).eval (largeInnerGraphLift C c T x) =
      Real.exp (r * (additiveBActionLength C x - largeInnerBoundary C c T x j)) := by
  rw [largeInnerTailExpression, linearExponential_eval, largeInnerBoundary_affine]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul, largeInnerGraphLift_first]
  change Real.exp (_ + _ * ((C.layout x).2.1 - (C.layout x).1 - _)) = _
  congr 1
  unfold additiveBActionLength
  ring

end Hilbert16.RawPackets.AdditiveBActionNormalization
