import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.CutCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.CutExponentials
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OldLinearCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ScalarExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
/-! # Literal independent arguments of the three additive segments

The original slow and fast coefficients remain independent multipliers.
Only bounded physical ratios enter ordinary operations. The input state is
supplied as its actual expression, before graph substitution.
Source: 10-terminal.tex:530–555,890–945; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Hilbert16.Blueprint Hilbert16.TerminalAnnuli

def segmentLength (j : Fin 3) (L T : ℝ) : ℝ := ![T, L - 2 * T, T] j

theorem segment_end (j : Fin 3) (L T : ℝ) :
    cutAction j.castSucc L T + segmentLength j L T = cutAction j.succ L T := by
  fin_cases j <;> simp [cutAction, segmentLength] <;> ring

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

def segmentRateExpression (T : ℝ) (j : Fin 3) : CallFreeTerminalExpression a :=
  ![.constant T, .add (terminalLinearExpression (outerMap C - innerMap C)) (.constant (-2 * T)),
    .constant T] j

theorem segmentRateExpression_eval (T : ℝ) (j : Fin 3) (x : Space a) :
    (segmentRateExpression C T j).eval x = segmentLength j (additiveBActionLength C x) T := by
  fin_cases j <;> simp [segmentRateExpression, segmentLength, TerminalExpression.eval,
    terminalLinearExpression_eval, outerMap, innerMap, firstMap, restMap, additiveBActionLength]
  ring

variable (δ M : ℝ) (hδ : |δ| < 1 / 4) (hM : 0 ≤ M)

def segmentLeftExpression (T : ℝ) (j : Fin 3) (i : Fin S.left.count) : CallFreeTerminalExpression a :=
  .mul (.mul (linearCoordinate (leftMap C) i)
    (powerExpression C δ M hδ hM T j.castSucc.castSucc 0 (S.leftPower i)))
    (leftExponential C T (S.left.weight i : ℝ) j.castSucc)

def segmentRightExpression (T : ℝ) (j : Fin 3) (i : Fin S.right.count) : CallFreeTerminalExpression a :=
  .mul (.mul (linearCoordinate (rightMap C) i)
    (powerExpression C δ M hδ hM T j.succ.castSucc 4 (S.rightPower i)))
    (rightExponential C T (S.right.weight i : ℝ) j.succ)

def segmentSlowExpression (T : ℝ) (j : Fin 3) (i : Fin S.slow.count) : CallFreeTerminalExpression a :=
  .mul (linearCoordinate (slowMap C) i)
    (powerExpression C δ M hδ hM T
      (if S.slow.exponent i < 0 then j.castSucc.castSucc else j.succ.castSucc)
      (if S.slow.exponent i < 0 then 0 else 4) (S.slow.exponent i))

def segmentParameterExpressions (T : ℝ) (j : Fin 3) : Fin (parameterCount S) → CallFreeTerminalExpression a :=
  Fin.append (Fin.append (segmentSlowExpression C δ M hδ hM T j) (linearCoordinate (parameterMap C)))
    ![quotientExpression C δ M hδ hM T 0 j.castSucc.castSucc,
      quotientExpression C δ M hδ hM T (if j = 1 then 2 else 1) j.castSucc.castSucc]

def segmentFreeExpressions (T reference : ℝ) (j : Fin 3) (v : CallFreeTerminalExpression a) :
    Fin (segmentCount S) → CallFreeTerminalExpression a :=
  Fin.append (fun _ : Fin 1 => segmentRateExpression C T j)
    (Fin.append (segmentLeftExpression C δ M hδ hM T j)
      (Fin.append (segmentRightExpression C δ M hδ hM T j)
        (Fin.append (fun _ : Fin 1 => .add v (.constant (-reference)))
          (segmentParameterExpressions C δ M hδ hM T j))))

end Hilbert16.RawPackets.AdditiveBActionNormalization
