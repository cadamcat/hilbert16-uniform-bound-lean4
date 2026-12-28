import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.CutCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.CutProfiles
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OldLinearCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
/-! # Affine fast exponentials at fixed additive cuts

Unbounded action lengths occur only in affine exponentials and algebraic
coordinates, not in arguments of ordinary analytic operations.
Source: 10-terminal.tex:530–555,914–945; 11-counting.tex:734–767.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Hilbert16.Blueprint

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

def cutConstant (T : ℝ) (i : Fin 4) : ℝ := ![0, T, -T, 0] i
def cutMap (i : Fin 4) : Space a →L[ℝ] ℝ :=
  ![0, 0, outerMap C - innerMap C, outerMap C - innerMap C] i

theorem cutMap_eval (T : ℝ) (i : Fin 4) (x : Space a) :
    cutConstant T i + cutMap C i x = cutAction i (additiveBActionLength C x) T := by
  fin_cases i <;> simp [cutConstant, cutMap, cutAction, outerMap, innerMap, firstMap, restMap,
    additiveBActionLength] <;> ring

def leftExponential (T b : ℝ) (i : Fin 4) : CallFreeTerminalExpression a :=
  linearExponential (-b * cutConstant T i) (-b • cutMap C i)

def rightExponential (T b : ℝ) (i : Fin 4) : CallFreeTerminalExpression a :=
  linearExponential (b * cutConstant T i) (-b • (outerMap C - innerMap C - cutMap C i))

theorem leftExponential_eval (T b : ℝ) (i : Fin 4) (x : Space a) :
    (leftExponential C T b i).eval x = Real.exp (-b * cutAction i (additiveBActionLength C x) T) := by
  rw [leftExponential, linearExponential_eval, ← cutMap_eval C T i x]
  congr 1
  change -b * cutConstant T i + -b * cutMap C i x = _
  ring

theorem rightExponential_eval (T b : ℝ) (i : Fin 4) (x : Space a) :
    (rightExponential C T b i).eval x =
      Real.exp (-b * (additiveBActionLength C x - cutAction i (additiveBActionLength C x) T)) := by
  rw [rightExponential, linearExponential_eval, ← cutMap_eval C T i x]
  congr 1
  change b * cutConstant T i + -b * ((C.layout x).2.1 - (C.layout x).1 - cutMap C i x) = _
  unfold additiveBActionLength
  ring

end Hilbert16.RawPackets.AdditiveBActionNormalization
