import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Flows.LocalAnalyticFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCallRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryGenerator
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerBroadMiddle
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.MixedKernel
/-! # Whole normalized secondary flows in the same endpoint sources -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}

theorem MixedBoundaryLargeEndpointData.secondary_source_domain (T : MixedBoundaryLargeEndpointData F)
    (A : ℝ) (n : ℕ) (left : Bool)
    (hnew : T.secondaryArguments A n left ∈ (T.source left).room.kernel.domain)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    (s,(T.source left).room.kernel.solution (T.secondaryArguments A n left) s) ∈
      mixedIntegerMiddleODEDomain D.referenceCertificate T.normalization A F.interior.center (T.endpointPoint n left) := by
  let Q := T.source left
  let R := T.fieldRoom left
  have hm := layerArgs_mem (R.integerSpec T.normalization) Q.room.thr Q.room.amp Q.room.inRad Q.room.pSlack
    Q.room.pSlack_small (_,s,Q.room.kernel.solution _ s) (Q.room.kernel.solution_room _ hnew s hs)
  rw [T.secondaryArguments_layerArgs] at hm
  exact R.integerField_source_domain T.normalization hm

theorem MixedBoundaryLargeEndpointData.secondary_source_derivative (T : MixedBoundaryLargeEndpointData F)
    (A : ℝ) (n : ℕ) (left : Bool)
    (hnew : T.secondaryArguments A n left ∈ (T.source left).room.kernel.domain)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt ((T.source left).room.kernel.solution (T.secondaryArguments A n left))
      (mixedIntegerMiddleODEField D.referenceCertificate T.normalization A F.interior.center (T.endpointPoint n left)
        (s,(T.source left).room.kernel.solution (T.secondaryArguments A n left) s)) s := by
  let Q := T.source left
  let R := T.fieldRoom left
  let u := T.secondaryArguments A n left
  have hd := Q.room.kernel.solution_derivative u hnew s hs
  have hf := (Q.room.certificate Q.positive).field_identity u s (Q.room.kernel.solution u s)
    (Q.room.kernel.solution_room u hnew s hs) hnew
  change Q.room.kernel.field (u,s,Q.room.kernel.solution u s) =
    (R.integerSpec T.normalization).base.field.realValue
      (Fin.append (Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => Q.room.kernel.solution u s))
        (layerParam _ _ _ u)) + layerRate _ _ _ u *
          (R.integerSpec T.normalization).field.realValue
            (layerArgs (R.integerSpec T.normalization) u s (Q.room.kernel.solution u s)) at hf
  rw [R.integerSpec_base_zero,zero_add,T.secondaryArguments_layerArgs] at hf
  have hq := congrArg Prod.fst (T.secondaryArguments_layout A n left)
  change layerRate _ _ _ u = T.endpointClock n left-2*A at hq
  rw [hq] at hf
  change Q.room.kernel.field (u,s,Q.room.kernel.solution u s) =
    (T.normalization.clock (D.referenceCertificate.layout (T.endpointPoint n left)).1-2*A)*
      (R.integerSpec T.normalization).field.realValue _ at hf
  rw [R.middle_broad_field] at hf
  rw [hf] at hd
  exact hd

/-- Analytic uniqueness identifies the entire actual secondary source
flow with the nested original path. The old endpoint input is never
assumed to belong to the original smaller admission box.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem mixed_boundary_large_secondary_flow_identity (T : MixedBoundaryLargeEndpointData F)
    (A : ℝ) (hA : 0 ≤ A) (n : ℕ) (left : Bool)
    (hcut : 2*A ≤ T.endpointClock n left)
    (hnew : T.secondaryArguments A n left ∈ (T.source left).room.kernel.domain) :
    EqOn ((T.source left).room.kernel.solution (T.secondaryArguments A n left))
      (T.secondaryState A n left) (Icc (0 : ℝ) 1) := by
  have hnewder := T.secondary_source_derivative A n left hnew
  have holdder := T.secondary_derivative A hA n left hcut
  apply Hilbert16.Flows.eqOn_Icc_of_analytic_right
    (mixedIntegerMiddleODEField_analytic D.referenceCertificate T.normalization A F.interior.center (T.endpointPoint n left))
    (HasDerivAt.continuousOn hnewder) (T.secondary_source_domain A n left hnew)
    (fun s hs => (hnewder s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (HasDerivAt.continuousOn holdder)
    (fun s hs => (holdder s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
  rw [(T.source left).room.kernel.solution_initial _ hnew,
    ((T.source left).room.certificate (T.source left).positive).input_identity _ hnew]
  exact congrArg (fun u => u.2.2.2.1) (T.secondaryArguments_layout A n left)

/-- Both selected source solutions are whole restrictions of the same
original admitted trajectory on the common selected sequence.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem MixedBoundaryLargeSecondaryCallData.flow_identity {T : MixedBoundaryLargeEndpointData F}
    (B : MixedBoundaryLargeSecondaryCallData T) (n : ℕ) (left : Bool) :
    EqOn ((T.source left).room.kernel.solution
      (T.secondaryArguments B.cutData.cut (B.subsequence n) left))
      (T.secondaryState B.cutData.cut (B.subsequence n) left) (Icc (0 : ℝ) 1) :=
  mixed_boundary_large_secondary_flow_identity T B.cutData.cut B.cutData.positive.le
    (B.subsequence n) left (B.tail n left).1.le (B.tail n left).2.2

/-- The transfers use the very sources whose independent chambers were
constructed, and return the actual original nested endpoint states.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem MixedBoundaryLargeSecondaryCallData.transfer_identity {T : MixedBoundaryLargeEndpointData F}
    (B : MixedBoundaryLargeSecondaryCallData T) (n : ℕ) (left : Bool) :
    (T.source left).room.kernel.transfer
      (T.secondaryArguments B.cutData.cut (B.subsequence n) left) =
        K.solution (T.originalPoint (B.subsequence n))
          (T.secondaryTime B.cutData.cut (B.subsequence n) left 1)-F.interior.center :=
  ((T.source left).room.kernel.transfer_identity _ (B.tail n left).2.2).trans
    (B.flow_identity n left (by norm_num))

end Hilbert16.RawPackets
