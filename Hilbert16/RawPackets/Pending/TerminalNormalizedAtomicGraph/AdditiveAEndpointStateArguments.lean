import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointActionAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointCompleteSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFiniteArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointOrdinaryResidualArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.TerminalModels.StableCoordinates
/-! # Independent input states for the endpoint operation arguments -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAEndpointFiniteStateArguments (A : ℝ) (right : Bool) (z : Space a × ℝ) :
    Space (S.ordinaryDimension + S.slow.count + 3 + 1) :=
  Fin.cons z.2 (additiveAEndpointActionParameters C A right z.1)

def additiveAEndpointFastStateArguments (A : ℝ) (right : Bool) (z : Space a × ℝ) :
    Space ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1) :=
  (stableLayout (S.ordinaryDimension + S.slow.count + 2)).symm
    ((additiveAEndpointActionLength C A right z.1)⁻¹, z.2,
      additiveAEndpointSlowParameters C A right z.1)

def additiveAEndpointResidualStateArguments (A : ℝ) (right : Bool) (D : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (z : Space a × ℝ) : Space (((S.ordinaryDimension + S.slow.count + 2) + 1) + 1 + 1) :=
  (stableLayout ((S.ordinaryDimension + S.slow.count + 2) + 1)).symm
    (additiveAEndpointActionLength C A right z.1 - D,
      op.value (additiveAEndpointFastStateArguments C A right z),
      stableResidualParameter (additiveAEndpointSlowParameters C A right z.1)
        (D / additiveAEndpointActionLength C A right z.1))

theorem additiveAEndpointFiniteStateArguments_original (A : ℝ) (right : Bool) (x : Space a) :
    additiveAEndpointFiniteStateArguments C A right (x, additiveAEndpointActionState C A right x 0) =
      additiveAEndpointFiniteArguments C A right x := rfl

theorem additiveAEndpointFastStateArguments_original (A : ℝ) (right : Bool) (x : Space a) :
    additiveAEndpointFastStateArguments C A right (x, additiveAEndpointActionState C A right x 0) =
      additiveAEndpointFastArguments C A right x := rfl

theorem additiveAEndpointResidualStateArguments_original (A : ℝ) (right : Bool) (D : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1)) (x : Space a) :
    additiveAEndpointResidualStateArguments C A right D op (x, additiveAEndpointActionState C A right x 0) =
      additiveAEndpointOrdinaryResidualArguments C A right D op x := rfl

theorem additiveAEndpointFiniteStateArguments_analytic (A : ℝ) (hA : 1 < A) (right : Bool)
    (z : Space a × ℝ) (hz : z.1 ∈ additiveAMiddleCutDomain C A) :
    AnalyticAt ℝ (additiveAEndpointFiniteStateArguments C A right) z := by
  have hp := (additiveAEndpointActionParameters_analytic C A hA right z.1 hz).comp
    (analyticAt_fst : AnalyticAt ℝ (Prod.fst : Space a × ℝ → Space a) z)
  apply AnalyticAt.pi
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact analyticAt_snd
  · simpa only [additiveAEndpointFiniteStateArguments, Fin.cons_succ, Function.comp_def,
      ContinuousLinearMap.proj_apply] using
      ((ContinuousLinearMap.proj i : Space (S.ordinaryDimension + S.slow.count + 3) →L[ℝ] ℝ).analyticAt _).comp hp

theorem additiveAEndpointFastStateArguments_analytic (A : ℝ) (hA : 1 < A) (right : Bool)
    (z : Space a × ℝ) (hz : z.1 ∈ additiveAMiddleCutDomain C A) :
    AnalyticAt ℝ (additiveAEndpointFastStateArguments C A right) z := by
  have hT := (additiveAEndpointActionLength_analytic C A hA right z.1 hz).comp
    (analyticAt_fst : AnalyticAt ℝ (Prod.fst : Space a × ℝ → Space a) z)
  have hs := (additiveAEndpointSlowParameters_analytic C A hA right z.1 hz).comp
    (analyticAt_fst : AnalyticAt ℝ (Prod.fst : Space a × ℝ → Space a) z)
  exact ((stableLayout (S.ordinaryDimension + S.slow.count + 2)).symm.toContinuousLinearMap.analyticAt _).comp
    ((hT.inv (additiveAEndpointActionLength_positive C A hA right hz).ne').prod (analyticAt_snd.prod hs))

theorem additiveAEndpointResidualStateArguments_analytic (A : ℝ) (hA : 1 < A) (right : Bool) (D : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (z : Space a × ℝ) (hz : z.1 ∈ additiveAMiddleCutDomain C A)
    (hop : additiveAEndpointFastStateArguments C A right z ∈ Metric.ball op.center op.radius) :
    AnalyticAt ℝ (additiveAEndpointResidualStateArguments C A right D op) z := by
  have hT := (additiveAEndpointActionLength_analytic C A hA right z.1 hz).comp
    (analyticAt_fst : AnalyticAt ℝ (Prod.fst : Space a × ℝ → Space a) z)
  have hs := (additiveAEndpointSlowParameters_analytic C A hA right z.1 hz).comp
    (analyticAt_fst : AnalyticAt ℝ (Prod.fst : Space a × ℝ → Space a) z)
  have hθ : AnalyticAt ℝ (fun z : Space a × ℝ => D / additiveAEndpointActionLength C A right z.1) z :=
    analyticAt_const.div hT (additiveAEndpointActionLength_positive C A hA right hz).ne'
  have hp : AnalyticAt ℝ (fun z : Space a × ℝ => stableResidualParameter
      (additiveAEndpointSlowParameters C A right z.1) (D / additiveAEndpointActionLength C A right z.1)) z := by
    apply AnalyticAt.pi
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [stableResidualParameter, Fin.append_left]
      exact ((ContinuousLinearMap.proj i : Space (S.ordinaryDimension + S.slow.count + 2) →L[ℝ] ℝ).analyticAt _).comp hs
    · simp only [stableResidualParameter, Fin.append_right]
      exact hθ
  have hv := (op.analytic _ (Metric.ball_subset_ball (by linarith [op.radius_positive]) hop)).comp
    (additiveAEndpointFastStateArguments_analytic C A hA right z hz)
  exact ((stableLayout ((S.ordinaryDimension + S.slow.count + 2) + 1)).symm.toContinuousLinearMap.analyticAt _).comp
    ((hT.sub analyticAt_const).prod (hv.prod hp))

end Hilbert16.RawPackets
