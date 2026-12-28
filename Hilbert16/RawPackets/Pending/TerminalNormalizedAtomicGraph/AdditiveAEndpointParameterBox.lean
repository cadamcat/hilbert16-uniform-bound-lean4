import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionProfileLimit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAmplitudeBounds
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveASegmentActionClock
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveASegmentActionFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.TerminalModels.BoundedActionField
import Hilbert16.TerminalModels.BoundedActionStableKernel
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.ComplexActionRealField
import Hilbert16.TerminalModels.StableRealField
/-! # The actual endpoint parameter tuples in fixed compact boxes -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

abbrev AdditiveAEndpointTuple (S : AdditiveASpec) :=
  ℝ × Space S.slow.count × ℝ × Space S.ordinaryDimension × ℝ

def additiveAEndpointTupleSlow {S : AdditiveASpec} (p : AdditiveAEndpointTuple S) :=
  slowActionParameter p.2.2.2.1 p.2.1 p.1 p.2.2.2.2

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAEndpointTuple (A : ℝ) (right : Bool) (x : Space a) : AdditiveAEndpointTuple S :=
  ((C.layout x).2.2.1 * (C.layout x).1 / additiveAEndpointInner C A right x,
    additiveASegmentActionAmplitudes C (additiveAEndpointInner C A right x) (additiveAEndpointOuter C A right x) x,
    additiveAEndpointActionState C A right x 0, (C.layout x).2.2.2.2.2,
    additiveASegmentActionLength (C.layout x).1 (C.layout x).2.2.1
      (additiveAEndpointInner C A right x) (additiveAEndpointOuter C A right x) / additiveAEndpointInner C A right x)

def additiveAEndpointParameterBox (A r : ℝ) : Set (AdditiveAEndpointTuple S) :=
  Icc (-C.amplitude) C.amplitude ×ˢ
    (Set.pi Set.univ (fun j => Icc (-additiveAEndpointAmplitudeBound C A j) (additiveAEndpointAmplitudeBound C A j)) ×ˢ
      (Icc (-r) r ×ˢ (closedBall S.parameterCenter C.parameterSlack ×ˢ Icc 0 (5 * A))))

theorem additiveAEndpointParameterBox_compact (A r : ℝ) :
    IsCompact (additiveAEndpointParameterBox C A r) :=
  isCompact_Icc.prod ((isCompact_univ_pi fun _ => isCompact_Icc).prod
    (isCompact_Icc.prod ((isCompact_closedBall _ _).prod isCompact_Icc)))

/-- All actual endpoint slow parameters and the actual input belong to
one fixed compact box after A and the original spare state radius are fixed.
Source: 10-terminal.tex:333–347,973–1029; 11-counting.tex:724–778. -/
theorem additiveAEndpointTuple_mem (A r : ℝ) (hA : 8 ≤ A) (right : Bool)
    {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A)
    (hstate : |additiveAEndpointActionState C A right x 0| ≤ r) :
    additiveAEndpointTuple C A right x ∈ additiveAEndpointParameterBox C A r := by
  have hAone : 1 < A := by linarith only [hA]
  have h := additiveAAction_admitted C hx.1
  have hp := additiveAEndpoint_interval C A hAone right hx
  have hlo := h.1.trans_le hp.1
  have ha : |(C.layout x).2.2.1| ≤ C.amplitude := ((C.admitted x).mp hx.1).2.2.1.le
  have hδ : |(C.layout x).2.2.1 * (C.layout x).1 / additiveAEndpointInner C A right x| ≤ C.amplitude := by
    rw [abs_div, abs_mul, abs_of_pos h.1, abs_of_pos hlo]
    apply (div_le_iff₀ hlo).mpr
    exact (mul_le_mul_of_nonneg_right ha h.1.le).trans
      (mul_le_mul_of_nonneg_left hp.1 C.amplitude_positive.le)
  refine ⟨abs_le.mp hδ, ?_, abs_le.mp hstate, ?_, ?_⟩
  · intro j _
    exact abs_le.mp (additiveAEndpoint_amplitude_bound C A hA right hx j)
  · rw [mem_closedBall, dist_eq_norm]
    exact ((C.admitted x).mp hx.1).2.2.2.2.2.le
  · have hb := additiveAEndpoint_action_ratio_bound C A hA right hx
    exact ⟨hb.1.le, hb.2⟩

/-- The slow tuple leaves the damping clock in its separate independent
slot; reading it from the actual endpoint tuple introduces no new tie. -/
theorem additiveAEndpointSlowProfiles_normalized (A : ℝ) (right : Bool)
    (x : Space a) (s z : ℝ) :
    slowRealActionProfiles (additiveAActionReverse S) (fun j => (S.slow.exponent j : ℝ))
      (stableSlowArgument (additiveAEndpointTupleSlow (additiveAEndpointTuple C A right x)) s z) =
    actionProfiles (additiveAActionReverse S) (fun j => (S.slow.exponent j : ℝ))
      (additiveAEndpointActionParameters C A right x, s, fun _ => z) :=
  slowRealActionProfiles_product _ _ _ _ _ _ _ _ _

end Hilbert16.RawPackets
