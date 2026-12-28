import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointActionAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointActionControls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointInitialSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleFlowIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveASegmentActionClock
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveASegmentActionFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.TerminalModels.StableCoordinates
/-! # Open old argument domains for endpoint initial operations -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

theorem additiveAEndpointActionLength_analytic (A : ℝ) (hA : 1 < A) (right : Bool) :
    AnalyticOnNhd ℝ (additiveAEndpointActionLength C A right) (additiveAMiddleCutDomain C A) := by
  intro x hx
  have hq := analyticAt_fst.comp (C.layout.toContinuousLinearMap.analyticAt x)
  have hp := additiveAEndpoint_interval C A hA right hx
  have hlo : AnalyticAt ℝ (additiveAEndpointInner C A right) x := by
    cases right
    · exact hq
    · exact additiveAMiddlePhysicalOuter_analytic C A hA x hx
  have hhi : AnalyticAt ℝ (additiveAEndpointOuter C A right) x := by
    cases right
    · exact analyticAt_fst.comp (additiveAMiddle_clocks_analytic C A x)
    · exact C.endpoint_analytic x hx.1
  exact additiveASegmentActionLength_analytic C hx.1 _ _ hlo hhi hp.1 hp.2.1

theorem additiveAEndpointSlowParameters_analytic (A : ℝ) (hA : 1 < A) (right : Bool) :
    AnalyticOnNhd ℝ (additiveAEndpointSlowParameters C A right) (additiveAMiddleCutDomain C A) := by
  intro x hx
  have hp := additiveAEndpointActionParameters_analytic C A hA right x hx
  apply AnalyticAt.pi
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa only [Function.comp_def, ContinuousLinearMap.proj_apply, additiveAEndpointSlowParameters,
      additiveAEndpointTupleSlow, additiveAEndpointTuple, additiveAEndpointActionParameters,
      additiveASegmentActionParameters, actionParameter, slowActionParameter,
      Fin.append_left, Fin.append_right, Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one] using
      ((ContinuousLinearMap.proj (Fin.castAdd 3 i) :
      Space (S.ordinaryDimension + S.slow.count + 3) →L[ℝ] ℝ).analyticAt _).comp hp
  · fin_cases i
    · simpa only [Function.comp_def, ContinuousLinearMap.proj_apply, additiveAEndpointSlowParameters,
      additiveAEndpointTupleSlow, additiveAEndpointTuple, additiveAEndpointActionParameters,
      additiveASegmentActionParameters, actionParameter, slowActionParameter,
      Fin.append_left, Fin.append_right, Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one] using
        ((ContinuousLinearMap.proj (Fin.natAdd (S.ordinaryDimension + S.slow.count) (0 : Fin 3)) :
        Space (S.ordinaryDimension + S.slow.count + 3) →L[ℝ] ℝ).analyticAt _).comp hp
    · simpa only [Function.comp_def, ContinuousLinearMap.proj_apply, additiveAEndpointSlowParameters,
      additiveAEndpointTupleSlow, additiveAEndpointTuple, additiveAEndpointActionParameters,
      additiveASegmentActionParameters, actionParameter, slowActionParameter,
      Fin.append_left, Fin.append_right, Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one] using
        ((ContinuousLinearMap.proj (Fin.natAdd (S.ordinaryDimension + S.slow.count) (1 : Fin 3)) :
        Space (S.ordinaryDimension + S.slow.count + 3) →L[ℝ] ℝ).analyticAt _).comp hp

/-- Initial endpoint states keep their old independent analytic dependence,
including the endpoint equal to the original input. -/
theorem additiveAEndpointInitialState_analytic (A : ℝ) (hA : 1 < A) (right : Bool) :
    AnalyticOnNhd ℝ (fun x => additiveAEndpointActionState C A right x 0)
      (additiveAMiddleCutDomain C A) := by
  have ha : AnalyticOnNhd ℝ (fun x =>
      if right then (if S.sign = -1 then additiveAMiddleOutput C A x else K.input x)
        else (if S.sign = -1 then K.input x else additiveAMiddleOutput C A x))
      (additiveAMiddleCutDomain C A) := by
    cases right <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      split_ifs <;> first
      | exact additiveAMiddleOutput_analytic C A hA
      | exact K.input_analytic.mono (fun _ hx => hx.1)
  exact AnalyticOnNhd.congr (additiveAMiddleCutDomain_open C A) ha
    (fun x hx => (additiveAEndpointActionState_endpoints C A hA right hx).1.symm)


theorem additiveAEndpointFastArguments_analytic (A : ℝ) (hA : 1 < A) (right : Bool) :
    AnalyticOnNhd ℝ (additiveAEndpointFastArguments C A right) (additiveAMiddleCutDomain C A) := by
  intro x hx
  have hT := (additiveAEndpointActionLength_analytic C A hA right x hx).inv
    (additiveAEndpointActionLength_positive C A hA right hx).ne'
  have hv := additiveAEndpointInitialState_analytic C A hA right x hx
  have hs := additiveAEndpointSlowParameters_analytic C A hA right x hx
  exact ((stableLayout (S.ordinaryDimension + S.slow.count + 2)).symm.toContinuousLinearMap.analyticAt _).comp
    (hT.prod (hv.prod hs))

def additiveAEndpointFastOpenDomain (A : ℝ) (right : Bool) (D : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1)) : Set (Space a) :=
  (additiveAMiddleCutDomain C A ∩ additiveAEndpointFastArguments C A right ⁻¹' Metric.ball op.center op.radius) ∩
    {x | D < additiveAEndpointActionLength C A right x}

/-- The actual initial-operation identity has an OPEN domain in every old
independent argument, before finite jet differentiation or graph ties.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem additiveAEndpointFastOpenDomain_open (A : ℝ) (hA : 1 < A) (right : Bool) (D : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1)) :
    IsOpen (additiveAEndpointFastOpenDomain C A right D op) := by
  have ha : ContinuousOn (additiveAEndpointFastArguments C A right) (additiveAMiddleCutDomain C A) :=
    fun x hx => (additiveAEndpointFastArguments_analytic C A hA right x hx).continuousAt.continuousWithinAt
  have hT : ContinuousOn (additiveAEndpointActionLength C A right) (additiveAMiddleCutDomain C A) :=
    fun x hx => (additiveAEndpointActionLength_analytic C A hA right x hx).continuousAt.continuousWithinAt
  have hleft : IsOpen (additiveAMiddleCutDomain C A ∩
      additiveAEndpointFastArguments C A right ⁻¹' Metric.ball op.center op.radius) := ha.isOpen_inter_preimage (additiveAMiddleCutDomain_open C A) Metric.isOpen_ball
  have hright := hT.isOpen_inter_preimage (additiveAMiddleCutDomain_open C A) (isOpen_Ioi (a := D))
  convert hleft.inter hright using 1
  ext x
  simp only [additiveAEndpointFastOpenDomain, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_setOf_eq, Set.mem_Ioi]
  tauto

end Hilbert16.RawPackets
