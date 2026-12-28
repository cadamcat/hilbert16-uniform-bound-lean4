import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointParameterBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointSmallInput
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.StableCoordinates
/-! # Actual endpoint inputs admitted to their previously chosen sources -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAEndpointResidualArguments (A : ℝ) (right : Bool) (D : ℝ) (x : Space a) :
    Space (((S.ordinaryDimension + S.slow.count + 2) + 1) + 1 + 1) :=
  (stableLayout ((S.ordinaryDimension + S.slow.count + 2) + 1)).symm
    (additiveAEndpointActionLength C A right x - D,
      additiveAEndpointActionState C A right x (D / additiveAEndpointActionLength C A right x),
      stableResidualParameter (additiveAEndpointSlowParameters C A right x)
        (D / additiveAEndpointActionLength C A right x))

def AdditiveAEndpointFastControls (A : ℝ) (right : Bool) (sequence : ℕ → Space a)
    (p : AdditiveAEndpointTuple S)
    (b : AdditiveAActionStableField S (additiveAEndpointTupleSlow p))
    (B : StableResidualField b.spec (additiveAEndpointTupleSlow p)) (Q : StableResidualSource B) : Prop :=
  Tendsto (fun n => additiveAEndpointActionLength C A right (sequence n)) atTop atTop ∧
  ∃ D : ℝ, 0 < D ∧
    ∃ op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1),
      op.center = (stableLayout (S.ordinaryDimension + S.slow.count + 2)).symm
        (0, p.2.2.1, additiveAEndpointTupleSlow p) ∧
      op.value op.center = p.2.2.1 * Real.exp (-D) ∧
      (∀ x ∈ additiveAMiddleCutDomain C A, D ≤ additiveAEndpointActionLength C A right x →
        additiveAEndpointFastArguments C A right x ∈ Metric.ball op.center op.radius →
        op.value (additiveAEndpointFastArguments C A right x) =
          additiveAEndpointActionState C A right x (D / additiveAEndpointActionLength C A right x)) ∧
      Tendsto (fun n => additiveAEndpointFastArguments C A right (sequence n)) atTop (𝓝 op.center) ∧
      Tendsto (fun n => additiveAEndpointActionLength C A right (sequence n) - D) atTop atTop ∧
      Tendsto (fun n => stableResidualParameter (additiveAEndpointSlowParameters C A right (sequence n))
        (D / additiveAEndpointActionLength C A right (sequence n))) atTop
        (𝓝 (stableResidualParameter (additiveAEndpointTupleSlow p) 0)) ∧
      Tendsto (fun n => additiveAEndpointActionState C A right (sequence n)
        (D / additiveAEndpointActionLength C A right (sequence n))) atTop
        (𝓝 (p.2.2.1 * Real.exp (-D))) ∧
      |p.2.2.1 * Real.exp (-D)| < Q.room.amp ∧
      ∀ᶠ n in atTop, D < additiveAEndpointActionLength C A right (sequence n) ∧
        additiveAEndpointFastArguments C A right (sequence n) ∈ Metric.ball op.center op.radius ∧
        additiveAEndpointResidualArguments C A right D (sequence n) ∈ Q.room.kernel.domain

/-- For any SAME already chosen endpoint source, a large actual endpoint
clock produces a fixed ordinary operation and admits its actual output
and residual arguments to that source. The cut is chosen after its radius.
Source: 10-terminal.tex:333–347,890–945,973–1029; 11-counting.tex:724–778. -/
theorem additiveA_endpoint_initial_source_admission
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (A : ℝ) (hA : 8 ≤ A) (right : Bool)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ additiveAMiddleCutDomain C A)
    (large : Tendsto (fun n => additiveAEndpointActionLength C A right (sequence n)) atTop atTop)
    (p : AdditiveAEndpointTuple S) (hδ : |p.1| < 1 / 4) (hM : 0 ≤ p.2.2.2.2)
    (hv : |p.2.2.1| < S.stateRadius)
    (hη : ‖p.2.2.2.1 - S.parameterCenter‖ < S.parameterRadius)
    (input_limit : Tendsto (fun n => additiveAEndpointActionState C A right (sequence n) 0)
      atTop (𝓝 p.2.2.1))
    (slow_limit : Tendsto (fun n => additiveAEndpointSlowParameters C A right (sequence n))
      atTop (𝓝 (additiveAEndpointTupleSlow p)))
    (b : AdditiveAActionStableField S (additiveAEndpointTupleSlow p))
    (B : StableResidualField b.spec (additiveAEndpointTupleSlow p)) (Q : StableResidualSource B) :
    AdditiveAEndpointFastControls C A right sequence p b B Q := by
  obtain ⟨D, hD, op, hcenter, hvalue, hidentity, hargs, hstate, hsmall, htail⟩ :=
    additiveA_endpoint_large_clock_small_initial_state C working A hA right sequence admitted large
      p.2.2.2.1 p.2.1 p.1 p.2.2.2.2 p.2.2.1 hδ hM hv hη input_limit slow_limit
      (Q.room.amp / 2) (half_pos Q.room.amp_pos)
  have hshift : Tendsto (fun n => D / additiveAEndpointActionLength C A right (sequence n))
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := D)).mul (tendsto_inv_atTop_zero.comp large)
  have hremaining : Tendsto (fun n => additiveAEndpointActionLength C A right (sequence n) - D)
      atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-D) large
  have hparam := stableResidualParameter_tendsto slow_limit hshift
  refine ⟨large, D, hD, op, hcenter, hvalue, hidentity, hargs, hremaining, hparam, hstate,
    hsmall.trans (half_lt_self Q.room.amp_pos), ?_⟩
  have hp' : Tendsto (fun n => ‖stableResidualParameter
      (additiveAEndpointSlowParameters C A right (sequence n))
      (D / additiveAEndpointActionLength C A right (sequence n)) -
      stableResidualParameter (additiveAEndpointTupleSlow p) 0‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using
      (hparam.sub_const (stableResidualParameter (additiveAEndpointTupleSlow p) 0)).norm
  filter_upwards [htail, large.eventually (eventually_gt_atTop D),
    hremaining.eventually (eventually_gt_atTop Q.room.thr),
    hp'.eventually (Iio_mem_nhds Q.room.slack_pos)] with n hn hDT hclock hparameter
  refine ⟨hDT, hn.2.1, ?_⟩
  change Q.room.thr < (stableLayout _ (additiveAEndpointResidualArguments C A right D (sequence n))).1 ∧
    |(stableLayout _ (additiveAEndpointResidualArguments C A right D (sequence n))).2.1| < Q.room.amp ∧
    ‖(stableLayout _ (additiveAEndpointResidualArguments C A right D (sequence n))).2.2 -
      stableResidualParameter (additiveAEndpointTupleSlow p) 0‖ < Q.room.slack
  simpa only [additiveAEndpointResidualArguments, ContinuousLinearEquiv.apply_symm_apply] using
    And.intro hclock (And.intro (hn.2.2.trans (half_lt_self Q.room.amp_pos)) hparameter)

end Hilbert16.RawPackets
