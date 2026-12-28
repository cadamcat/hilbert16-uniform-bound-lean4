import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Flows.LocalAnalyticFlow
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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryGenerator
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Whole secondary flows in the same actual endpoint sources -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates}

theorem MixedZeroSlopeEndpointData.secondary_source_domain (D : MixedZeroSlopeEndpointData U)
    (A : ℝ) (n : ℕ) (left : Bool)
    (hnew : D.secondaryArguments A n left ∈ (D.source left).room.kernel.domain)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    (s,(D.source left).room.kernel.solution (D.secondaryArguments A n left) s) ∈
      mixedIntegerMiddleODEDomain C D.normalization A V.center (D.endpointPoint n left) := by
  let Q := D.source left
  let R := D.fieldRoom left
  have hm := layerArgs_mem (R.integerSpec D.normalization) Q.room.thr Q.room.amp Q.room.inRad Q.room.pSlack
    Q.room.pSlack_small (_,s,Q.room.kernel.solution _ s) (Q.room.kernel.solution_room _ hnew s hs)
  rw [D.secondaryArguments_layerArgs] at hm
  exact R.integerField_source_domain D.normalization hm

theorem MixedZeroSlopeEndpointData.secondary_source_derivative (D : MixedZeroSlopeEndpointData U)
    (A : ℝ) (n : ℕ) (left : Bool)
    (hnew : D.secondaryArguments A n left ∈ (D.source left).room.kernel.domain)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt ((D.source left).room.kernel.solution (D.secondaryArguments A n left))
      (mixedIntegerMiddleODEField C D.normalization A V.center (D.endpointPoint n left)
        (s,(D.source left).room.kernel.solution (D.secondaryArguments A n left) s)) s := by
  let Q := D.source left
  let R := D.fieldRoom left
  let u := D.secondaryArguments A n left
  have hd := Q.room.kernel.solution_derivative u hnew s hs
  have hf := (Q.room.certificate Q.positive).field_identity u s (Q.room.kernel.solution u s)
    (Q.room.kernel.solution_room u hnew s hs) hnew
  change Q.room.kernel.field (u,s,Q.room.kernel.solution u s) =
    (R.integerSpec D.normalization).base.field.realValue
      (Fin.append (Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => Q.room.kernel.solution u s))
        (layerParam _ _ _ u)) + layerRate _ _ _ u *
          (R.integerSpec D.normalization).field.realValue
            (layerArgs (R.integerSpec D.normalization) u s (Q.room.kernel.solution u s)) at hf
  rw [R.integerSpec_base_zero,zero_add,D.secondaryArguments_layerArgs] at hf
  have hq := congrArg Prod.fst (D.secondaryArguments_layout A n left)
  change layerRate _ _ _ u = D.endpointClock n left-2*A at hq
  rw [hq] at hf
  change Q.room.kernel.field (u,s,Q.room.kernel.solution u s) =
    (D.normalization.clock (C.layout (D.endpointPoint n left)).1-2*A)*
      (R.integerSpec D.normalization).field.realValue _ at hf
  rw [R.middle_broad_field] at hf
  rw [hf] at hd
  exact hd

/-- Analytic uniqueness identifies the entire actual secondary source
flow with the nested original path. The old endpoint input is never
assumed to belong to the original smaller admission box.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem mixed_zero_slope_secondary_flow_identity (D : MixedZeroSlopeEndpointData U)
    (hdamp : S.damped = false) (A : ℝ) (hA : 0 ≤ A) (n : ℕ) (left : Bool)
    (hcut : 2*A ≤ D.endpointClock n left)
    (hnew : D.secondaryArguments A n left ∈ (D.source left).room.kernel.domain) :
    EqOn ((D.source left).room.kernel.solution (D.secondaryArguments A n left))
      (D.secondaryState A n left) (Icc (0 : ℝ) 1) := by
  have hnewder := D.secondary_source_derivative A n left hnew
  have holdder := D.secondary_derivative hdamp A hA n left hcut
  apply Hilbert16.Flows.eqOn_Icc_of_analytic_right
    (mixedIntegerMiddleODEField_analytic C D.normalization A V.center (D.endpointPoint n left))
    (HasDerivAt.continuousOn hnewder) (D.secondary_source_domain A n left hnew)
    (fun s hs => (hnewder s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (HasDerivAt.continuousOn holdder)
    (fun s hs => (holdder s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
  rw [(D.source left).room.kernel.solution_initial _ hnew,
    ((D.source left).room.certificate (D.source left).positive).input_identity _ hnew]
  exact congrArg (fun u => u.2.2.2.1) (D.secondaryArguments_layout A n left)

/-- Both selected source solutions are whole restrictions of the same
original admitted trajectory on the common selected sequence.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem MixedZeroSlopeSecondaryCallData.flow_identity {D : MixedZeroSlopeEndpointData U}
    (T : MixedZeroSlopeSecondaryCallData D) (hdamp : S.damped = false) (n : ℕ) (left : Bool) :
    EqOn ((D.source left).room.kernel.solution
      (D.secondaryArguments T.cutData.cut (T.subsequence n) left))
      (D.secondaryState T.cutData.cut (T.subsequence n) left) (Icc (0 : ℝ) 1) :=
  mixed_zero_slope_secondary_flow_identity D hdamp T.cutData.cut T.cutData.positive.le
    (T.subsequence n) left (T.tail n left).1.le (T.tail n left).2.2

/-- The transfers use the very sources whose independent chambers were
constructed, and return the actual original nested endpoint states.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem MixedZeroSlopeSecondaryCallData.transfer_identity {D : MixedZeroSlopeEndpointData U}
    (T : MixedZeroSlopeSecondaryCallData D) (hdamp : S.damped = false) (n : ℕ) (left : Bool) :
    (D.source left).room.kernel.transfer
      (D.secondaryArguments T.cutData.cut (T.subsequence n) left) =
        K.solution (D.originalPoint (T.subsequence n))
          (D.secondaryTime T.cutData.cut (T.subsequence n) left 1)-V.center :=
  ((D.source left).room.kernel.transfer_identity _ (T.tail n left).2.2).trans
    (T.flow_identity hdamp n left (by norm_num))

end Hilbert16.RawPackets
