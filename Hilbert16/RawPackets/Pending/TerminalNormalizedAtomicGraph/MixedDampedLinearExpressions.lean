import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedFastSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
/-! # Original independent linear coordinates for mixed finite expressions -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

def mixedDampedClockLinear {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) : Space a →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp C.layout.toContinuousLinearMap)

def mixedDampedInputLinear {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) : Space a →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ (Space S.right.count) _).comp
    ((ContinuousLinearMap.snd ℝ (Space S.left.count) _).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp
        ((ContinuousLinearMap.snd ℝ ℝ _).comp C.layout.toContinuousLinearMap))))

def mixedDampedParameterLinear {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) : Space a →L[ℝ] Space (mixedDampedParameterCount S) :=
  let L := C.layout.toContinuousLinearMap
  let rest := (ContinuousLinearMap.snd ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp L)
  let tail := (ContinuousLinearMap.snd ℝ (Space S.left.count) _).comp rest
  let last := (ContinuousLinearMap.snd ℝ (Space S.right.count) _).comp tail
  ContinuousLinearMap.pi fun j => Fin.addCases
    (fun _ => (ContinuousLinearMap.fst ℝ ℝ _).comp L)
    (fun k => Fin.addCases
      (fun k => Fin.addCases
        (fun i => (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ (Space S.left.count) _).comp rest))
        (fun i => (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ (Space S.right.count) _).comp tail)) k)
      (fun i => (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp last)) k) j

theorem mixedDampedClockLinear_apply {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (x : Space a) : mixedDampedClockLinear C x = (C.layout x).2.1 := rfl

theorem mixedDampedInputLinear_apply {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (x : Space a) : mixedDampedInputLinear C x = (C.layout x).2.2.2.2.1 := rfl

theorem mixedDampedParameterLinear_apply {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (x : Space a) : mixedDampedParameterLinear C x = mixedDampedSlowParameters C x := by
  ext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp [mixedDampedParameterLinear, mixedDampedSlowParameters, mixedDampedParameter]
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
        simp [mixedDampedParameterLinear, mixedDampedSlowParameters, mixedDampedParameter]
    · simp [mixedDampedParameterLinear, mixedDampedSlowParameters, mixedDampedParameter]

def mixedDampedClockExpression {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) : CallFreeTerminalExpression a := terminalLinearExpression (mixedDampedClockLinear C)

def mixedDampedInputExpression {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) : CallFreeTerminalExpression a := terminalLinearExpression (mixedDampedInputLinear C)

def mixedDampedParameterExpression {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (j : Fin (mixedDampedParameterCount S)) : CallFreeTerminalExpression a :=
  terminalLinearExpression ((ContinuousLinearMap.proj j).comp (mixedDampedParameterLinear C))

theorem mixedDampedClockExpression_eval {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (x : Space a) : (mixedDampedClockExpression C).eval x = (C.layout x).2.1 :=
  terminalLinearExpression_eval _ _

theorem mixedDampedInputExpression_eval {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (x : Space a) : (mixedDampedInputExpression C).eval x = (C.layout x).2.2.2.2.1 :=
  terminalLinearExpression_eval _ _

theorem mixedDampedParameterExpression_eval {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (j : Fin (mixedDampedParameterCount S)) (x : Space a) :
    (mixedDampedParameterExpression C j).eval x = mixedDampedSlowParameters C x j := by
  rw [mixedDampedParameterExpression, terminalLinearExpression_eval]
  exact congrFun (mixedDampedParameterLinear_apply C x) j

end Hilbert16.RawPackets
