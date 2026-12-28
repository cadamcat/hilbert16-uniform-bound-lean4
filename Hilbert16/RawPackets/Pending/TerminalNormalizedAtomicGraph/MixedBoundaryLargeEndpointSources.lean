import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallRegimeSubsequence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeActualCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAuxiliarySelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeCallAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointFields
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Original normalized paths construct both broad endpoint sources -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  (F : MixedBoundaryLargeSource D limit)

namespace MixedBoundaryLargeSource

/-- Both bounded-second-clock sources use the actual old coefficient
limits, the same interior center and the same fixed reciprocal cut.
The original broad paths supply every state and domain bound.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–789,838–871. -/
theorem actual_endpoint_sources (admitted : ∀ n, sequence n ∈ K.domain)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (middle : F.MiddleCallRoom) : Nonempty (MixedBoundaryLargeEndpointData F) := by
  obtain ⟨Q,tail,⟨room⟩⟩ := middle
  obtain ⟨σ,hσ,β,ξ,hβ,hβS,hbox,hconv,hpaths⟩ :=
    F.endpoint_nonclock_selection working Q (fun n => (tail n).1.2)
  let Q' := Q.reindex σ hσ
  let room' := terminalCallRoom_subsequence F.middleCall
    (fun n => F.middleAnchor (sequence (F.index (Q.subsequence n)))) σ hσ.tendsto_atTop room
  obtain ⟨hl,hw⟩ := F.endpoint_clock_limits admitted
  have clocks (left : Bool) (n : ℕ) :
      (D.referenceCertificate.layout (F.actualEndpointArguments left (sequence (F.index (Q'.subsequence n))))).1 =
        (D.arguments (sequence (F.index (Q'.subsequence n)))).1*F.shift (sequence (F.index (Q'.subsequence n))) ∧
      (D.referenceCertificate.layout (F.actualEndpointArguments left (sequence (F.index (Q'.subsequence n))))).2.1 =
        (D.arguments (sequence (F.index (Q'.subsequence n)))).2.1*F.shift (sequence (F.index (Q'.subsequence n))) := by
    rw [actualEndpointArguments,F.endpoint_layout]
    exact ⟨rfl,rfl⟩
  have large (left : Bool) : Tendsto (fun n => (D.referenceCertificate.layout
      (F.actualEndpointArguments left (sequence (F.index (Q'.subsequence n))))).1) atTop atTop :=
    (hl.comp Q'.strictMono.tendsto_atTop).congr' (Eventually.of_forall fun n => (clocks left n).1.symm)
  have finite (left : Bool) : Tendsto (fun n => (D.referenceCertificate.layout
      (F.actualEndpointArguments left (sequence (F.index (Q'.subsequence n))))).2.1) atTop (𝓝 F.cut) :=
    (hw.comp Q'.strictMono.tendsto_atTop).congr' (Eventually.of_forall fun n => (clocks left n).2.symm)
  have hdata (left : Bool) := F.endpoint_parameters
    (fun n => F.actualEndpointArguments left (sequence (F.index (Q'.subsequence n))))
    (ξ left) (hconv left) (finite left)
  let R := fun left : Bool => Classical.choice (F.endpoint_field_room (ξ left) β (hbox left))
  obtain ⟨N⟩ := mixed_charge_normalization_exists D.spec
  let sources := fun left : Bool => Classical.choice (mixed_integer_source_exists (R left) N)
  refine ⟨{ selection := Q',middleRoom := room',middle_admitted := fun n => tail (σ n)
            bound := β,bound_positive := hβ,bound_small := hβS
            endpointLimit := ξ,limit_box := hbox,ordinary := hconv,large := large,finite := finite
            parameters := fun left => (hdata left).1,initial := fun left => (hdata left).2
            fieldRoom := R,normalization := N,source := sources,paths := ?_ }⟩
  intro n left t ht
  let x := sequence (F.index (Q'.subsequence n))
  have hp := D.arguments_positive (Q'.admitted n)
  have hδ : F.shift x ∈ Icc (0 : ℝ) 1 :=
    ⟨(mixedReciprocalCut_bounds F.cut _ _ F.cut_positive.le hp.1 hp.2).1,
      (show F.shift x < 1/2 from (tail (σ n)).1.2).le.trans (by norm_num)⟩
  exact ⟨hpaths n left t ht,F.endpoint_derivative left (Q'.admitted n) hδ _ t ht,
    F.endpoint_domain left (Q'.admitted n) hδ _ t ht⟩

end MixedBoundaryLargeSource
end Hilbert16.RawPackets
