import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryActualNormalization
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeActualCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedClockConeLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.TerminalAnnuli.MixedKernel
/-! # Original endpoint paths for the divergent shifted-clock source -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  (F : MixedBoundaryLargeSource D limit)

namespace MixedBoundaryLargeSource

def endpointArguments (left : Bool) (x : Space a) (v : ℝ) :=
  mixedEndpointArguments D.referenceCertificate (F.shift x) left (D.referencePoint x) v

def actualEndpointArguments (left : Bool) (x : Space a) :=
  F.endpointArguments left x (K.solution x (mixedEndpointTime (F.shift x) left 0))

theorem endpoint_layout (left : Bool) (x : Space a) (v : ℝ) :
    D.referenceCertificate.layout (F.endpointArguments left x v) =
      mixedFiniteEndpointParameters D.spec (D.arguments x) (F.shift x) left v := by
  rw [endpointArguments,mixedEndpointArguments_layout,D.reference_layout]

/-- The chart supplies coordinates; the original trajectory supplies the
actual differential equation and analytic-domain membership throughout
both endpoint paths. Source: 10-terminal.tex:890–945,973–1029. -/
theorem endpoint_derivative (left : Bool) {x : Space a} (hx : x ∈ K.domain)
    (hδ : F.shift x ∈ Icc (0 : ℝ) 1) (v t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun u => K.solution x (mixedEndpointTime (F.shift x) left u)-D.spec.stateCenter)
      (mixedFiniteField D.spec (D.referenceCertificate.layout (F.endpointArguments left x v),t,
        K.solution x (mixedEndpointTime (F.shift x) left t)-D.spec.stateCenter)) t := by
  have hd := ((D.original_path hx _ (mixedEndpointTime_mem _ left hδ t ht)).1).comp t
    (mixedEndpointTime_derivative (F.shift x) left t)
  rw [F.endpoint_layout,mixedFiniteEndpoint_field]
  simpa only [Function.comp_def,mul_comm] using! hd

theorem endpoint_domain (left : Bool) {x : Space a} (hx : x ∈ K.domain)
    (hδ : F.shift x ∈ Icc (0 : ℝ) 1) (v t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (D.referenceCertificate.layout (F.endpointArguments left x v),t,
      K.solution x (mixedEndpointTime (F.shift x) left t)-D.spec.stateCenter) ∈ mixedFiniteDomain D.spec := by
  rw [F.endpoint_layout]
  change complexify (mixedFiniteArgument D.spec _) ∈ D.spec.field.domain
  rw [mixedFiniteEndpoint_argument]
  exact (D.original_path hx _ (mixedEndpointTime_mem _ left hδ t ht)).2

/-- Both endpoint lengths diverge while their second clocks converge to
the single fixed cut chosen after the source. Source: 10-terminal.tex:890–945. -/
theorem endpoint_clock_limits (admitted : ∀ n, sequence n ∈ K.domain) :
    Tendsto (fun n => (D.arguments (sequence (F.index n))).1*F.shift (sequence (F.index n))) atTop atTop ∧
    Tendsto (fun n => (D.arguments (sequence (F.index n))).2.1*F.shift (sequence (F.index n))) atTop (𝓝 F.cut) := by
  have positive (n : ℕ) := D.arguments_positive (admitted (F.index n))
  have hi := mixed_zero_ratio_reciprocal _ _ positive F.ratio_limit
  have hl : Tendsto (fun n => mixedReciprocalEndpointLength F.cut
      (D.arguments (sequence (F.index n))).1 (D.arguments (sequence (F.index n))).2.1) atTop atTop := by
    simpa only [mixedReciprocalEndpointLength,add_comm] using!
      (tendsto_atTop_add_const_left atTop (1 : ℝ) hi).const_mul_atTop F.cut_positive
  have hw : Tendsto (fun n => mixedReciprocalEndpointDamping F.cut
      (D.arguments (sequence (F.index n))).1 (D.arguments (sequence (F.index n))).2.1) atTop (𝓝 F.cut) := by
    simpa only [mixedReciprocalEndpointDamping,add_zero,mul_one,index] using
      (tendsto_const_nhds (x := F.cut)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).add F.ratio_limit)
  refine ⟨hl.congr' (Eventually.of_forall fun n => ?_),hw.congr' (Eventually.of_forall fun n => ?_)⟩
  · exact (mixedReciprocalCut_clock_identities _ _ _ (positive n).1.ne' (positive n).2.ne').1.symm
  · exact (mixedReciprocalCut_clock_identities _ _ _ (positive n).1.ne' (positive n).2.ne').2.symm

end MixedBoundaryLargeSource
end Hilbert16.RawPackets
