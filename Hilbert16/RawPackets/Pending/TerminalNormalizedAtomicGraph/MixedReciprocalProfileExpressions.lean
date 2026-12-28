import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalRatioGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSmallExponential
/-! # Fixed affine exponents for reciprocal-cut mixed profiles -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)

def mixedReciprocalProfileLinear (A : ℝ) (R : MixedRateList) (j : Fin R.count)
    (opposite : Bool) : Space (a+2) →L[ℝ] ℝ :=
  let ratios := ((A*(R.intercept j : ℝ)) • (ContinuousLinearMap.proj ((0 : Fin 2).natAdd a))) +
    ((A*(R.slope j : ℝ)) • (ContinuousLinearMap.proj ((1 : Fin 2).natAdd a)))
  if opposite then
    ((-(R.intercept j : ℝ)) • ((mixedLengthLinear C).comp (firstBlockCLM a 2)) +
      (-(R.slope j : ℝ)) • ((mixedSecondClockLinear C).comp (firstBlockCLM a 2))) + ratios
  else -ratios

def mixedReciprocalProfileExpression (A : ℝ) (R : MixedRateList) (j : Fin R.count)
    (opposite : Bool) (e : CallFreeTerminalExpression a) : CallFreeTerminalExpression (a+2) :=
  .mul (mixedReciprocalOldExpression e)
    (terminalLinearExponential
      (if opposite then A*((R.intercept j : ℝ)+(R.slope j : ℝ))
        else -A*((R.intercept j : ℝ)+(R.slope j : ℝ)))
      (mixedReciprocalProfileLinear C A R j opposite))

theorem mixedReciprocalProfileExpression_regular (A : ℝ) (R : MixedRateList) (j : Fin R.count)
    (opposite : Bool) (e : CallFreeTerminalExpression a) (z : Space (a+2))
    (he : e.RegularAt (firstBlockCLM a 2 z)) :
    (mixedReciprocalProfileExpression C A R j opposite e).RegularAt z :=
  ⟨mixedReciprocalOldExpression_regular e z he,trivial⟩

/-- The two reciprocal ratios enter only as affine graph coordinates.
The profile formula contains no unbounded analytic-box argument and keeps
all original amplitudes independent on the whole old open domain.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem mixedReciprocalProfileExpression_eval (A : ℝ) (R : MixedRateList) (j : Fin R.count)
    (opposite : Bool) (e : CallFreeTerminalExpression a) (x : Space a)
    (hL : (C.layout x).1 ≠ 0) (hW : (C.layout x).2.1 ≠ 0) :
    (mixedReciprocalProfileExpression C A R j opposite e).eval
      (terminalGraphLift (mixedReciprocalRatios C) x) =
      e.eval x * Real.exp (-((R.intercept j : ℝ)*(C.layout x).1 +
        (R.slope j : ℝ)*(C.layout x).2.1)*
        (if opposite then 1-mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1
          else mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1)) := by
  change (mixedReciprocalOldExpression e).eval _ * _ = _
  rw [mixedReciprocalOldExpression_eval C,terminalLinearExponential_eval]
  have hf : firstBlockCLM a 2 (terminalGraphLift (mixedReciprocalRatios C) x) = x := by
    ext k
    exact Fin.append_left _ _ k
  have hrat := mixedReciprocalRatioGraph_branch C x
  have h₀ : terminalGraphLift (mixedReciprocalRatios C) x ((0 : Fin 2).natAdd a) =
      (C.layout x).1/(C.layout x).2.1 := by
    rw [terminalGraphLift,Fin.append_right]
    exact congrFun hrat 0
  have h₁ : terminalGraphLift (mixedReciprocalRatios C) x ((1 : Fin 2).natAdd a) =
      (C.layout x).2.1/(C.layout x).1 := by
    rw [terminalGraphLift,Fin.append_right]
    exact congrFun hrat 1
  have hl : mixedLengthLinear C x = (C.layout x).1 := rfl
  have hw : mixedSecondClockLinear C x = (C.layout x).2.1 := rfl
  congr 2
  cases opposite <;>
    simp only [mixedReciprocalProfileLinear,Bool.false_eq_true,ite_false,ite_true,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,hf,h₀,h₁,hl,hw,mixedReciprocalCut] <;>
    field_simp [hL,hW] <;> ring

end Hilbert16.RawPackets
