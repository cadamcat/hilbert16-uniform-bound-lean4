import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
/-! # Explicit ordinary and source-backed endpoint pieces -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

/-- An endpoint formula retains either its actual finite operation or
its fast operation and the actual residual source. The input state is
independent of every old argument until the composition is evaluated. -/
inductive AdditiveAEndpointPiece (S : AdditiveASpec) where
  | finite (op : BoundedAnalyticOperation (S.ordinaryDimension + S.slow.count + 3 + 1))
  | large (center : Space (S.ordinaryDimension + S.slow.count + 2))
      (b : AdditiveAActionStableField S center) (B : StableResidualField b.spec center)
      (Q : StableResidualSource B) (D : ℝ)
      (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}

def AdditiveAEndpointPiece.value (P : AdditiveAEndpointPiece S) (C : AdditiveACertificate K S)
    (A : ℝ) (right : Bool) (z : Space a × ℝ) : ℝ :=
  match P with
  | .finite op => op.value (additiveAEndpointFiniteStateArguments C A right z)
  | .large _ _ _ Q D op => Q.room.kernel.transfer (additiveAEndpointResidualStateArguments C A right D op z)

def additiveAEndpointFastStateDomain (C : AdditiveACertificate K S) (A : ℝ) (right : Bool) (D : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1)) :
    Set (Space a × ℝ) :=
  ((Prod.fst ⁻¹' additiveAMiddleCutDomain C A) ∩
    additiveAEndpointFastStateArguments C A right ⁻¹' Metric.ball op.center op.radius) ∩
      {z | D < additiveAEndpointActionLength C A right z.1}

def AdditiveAEndpointPiece.domain (P : AdditiveAEndpointPiece S) (C : AdditiveACertificate K S)
    (A : ℝ) (right : Bool) : Set (Space a × ℝ) :=
  match P with
  | .finite op => (Prod.fst ⁻¹' additiveAMiddleCutDomain C A) ∩
      additiveAEndpointFiniteStateArguments C A right ⁻¹' Metric.ball op.center op.radius
  | .large _ _ _ Q D op => additiveAEndpointFastStateDomain C A right D op ∩
      additiveAEndpointResidualStateArguments C A right D op ⁻¹' Q.room.kernel.domain

theorem additiveAEndpointFastStateDomain_open (C : AdditiveACertificate K S)
    (A : ℝ) (hA : 1 < A) (right : Bool) (D : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1)) :
    IsOpen (additiveAEndpointFastStateDomain C A right D op) := by
  let U : Set (Space a × ℝ) := Prod.fst ⁻¹' additiveAMiddleCutDomain C A
  have hU : IsOpen U := (additiveAMiddleCutDomain_open C A).preimage continuous_fst
  have ha : ContinuousOn (additiveAEndpointFastStateArguments C A right) U := fun z hz =>
    (additiveAEndpointFastStateArguments_analytic C A hA right z hz).continuousAt.continuousWithinAt
  have hT : ContinuousOn (fun z : Space a × ℝ => additiveAEndpointActionLength C A right z.1) U := fun z hz =>
    ((additiveAEndpointActionLength_analytic C A hA right z.1 hz).comp
      (analyticAt_fst : AnalyticAt ℝ (Prod.fst : Space a × ℝ → Space a) z)).continuousAt.continuousWithinAt
  have hl := ha.isOpen_inter_preimage hU (Metric.isOpen_ball (x := op.center) (ε := op.radius))
  have hr := hT.isOpen_inter_preimage hU (isOpen_Ioi (a := D))
  convert hl.inter hr using 1
  ext z
  simp only [additiveAEndpointFastStateDomain, U, mem_inter_iff, mem_preimage, mem_setOf_eq, mem_Ioi]
  tauto

theorem AdditiveAEndpointPiece.domain_open (P : AdditiveAEndpointPiece S)
    (C : AdditiveACertificate K S) (A : ℝ) (hA : 1 < A) (right : Bool) :
    IsOpen (P.domain C A right) := by
  cases P with
  | finite op =>
      exact (show ContinuousOn (additiveAEndpointFiniteStateArguments C A right)
        (Prod.fst ⁻¹' additiveAMiddleCutDomain C A) from fun z hz =>
          (additiveAEndpointFiniteStateArguments_analytic C A hA right z hz).continuousAt.continuousWithinAt).isOpen_inter_preimage
            ((additiveAMiddleCutDomain_open C A).preimage continuous_fst) Metric.isOpen_ball
  | large center b B Q D op =>
      exact (show ContinuousOn (additiveAEndpointResidualStateArguments C A right D op)
        (additiveAEndpointFastStateDomain C A right D op) from fun z hz =>
          (additiveAEndpointResidualStateArguments_analytic C A hA right D op z hz.1.1 hz.1.2).continuousAt.continuousWithinAt).isOpen_inter_preimage
            (additiveAEndpointFastStateDomain_open C A hA right D op) Q.room.kernel.domain_open

theorem AdditiveAEndpointPiece.value_analytic (P : AdditiveAEndpointPiece S)
    (C : AdditiveACertificate K S) (A : ℝ) (hA : 1 < A) (right : Bool) :
    AnalyticOnNhd ℝ (P.value C A right) (P.domain C A right) := by
  intro z hz
  cases P with
  | finite op =>
      exact (op.analytic _ (Metric.ball_subset_ball (by linarith [op.radius_positive]) hz.2)).comp
        (additiveAEndpointFiniteStateArguments_analytic C A hA right z hz.1)
  | large center b B Q D op =>
      exact (Q.room.kernel.transfer_analytic _ hz.2).comp
        (additiveAEndpointResidualStateArguments_analytic C A hA right D op z hz.1.1.1 hz.1.1.2)

theorem AdditiveAEndpointPiece.domain_cut (P : AdditiveAEndpointPiece S)
    (C : AdditiveACertificate K S) (A : ℝ) (right : Bool) {z : Space a × ℝ}
    (hz : z ∈ P.domain C A right) : z.1 ∈ additiveAMiddleCutDomain C A := by
  cases P with
  | finite op => exact hz.1
  | large center b B Q D op => exact hz.1.1.1

end Hilbert16.RawPackets
