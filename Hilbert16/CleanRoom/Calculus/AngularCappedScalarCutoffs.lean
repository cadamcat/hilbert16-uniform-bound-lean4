import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomBounds
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
/-! # Cutoff replies at a smaller cap

When the actual family already fits the lower angles, the selected
reply keeps its finite cuts and its original cutoff sources.
Source: 03-separation.tex:91–112,142–205;
04-calculus.tex:34–77,223–241,407–429.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open private originalIndex from Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomBounds

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {growth : PacketRequest m n k b → ℝ} {A : ControlledPacketTests F b R ι}

/-- The angular ceiling does not enter the finite truncation choices. -/
def WorkingCuts.onAngleCeiling (cuts : WorkingCuts C R) (model : PacketRequest m n k b) :
    WorkingCuts C (requestOnOrdinaryRoomWithGeometry R R.ordinary R.retainedJoins model) where
  truncation := cuts.truncation
  truncation_terms := cuts.truncation_terms
  child_use := cuts.child_use
  backgroundTruncation := cuts.backgroundTruncation
  backgroundTruncation_terms := cuts.backgroundTruncation_terms
  background_child_use := cuts.background_child_use

/-- The selected cutoff response can be read with a ceiling on its
actual contours, while retaining the cuts, growth and source losses. -/
theorem ScalarReplyWithCutoffs.onAngleCeiling {cuts : WorkingCuts C R}
    {seed : ∀ i, PacketFlagEvaluation C (A.test i)} {source join : ℝ}
    (shape : ∀ P Q, P.SameGrowthShape Q → growth P = growth Q)
    (model : PacketRequest m n k b) (angle : PacketFamilyJoinCeilings A model)
    (reply : ScalarReplyWithCutoffs A cuts seed growth source join) :
    let O := R.ordinary
    let range := PacketFamilyOrdinaryRange.of_box_subset A O Subset.rfl
    ScalarReplyWithCutoffs (packetFamilyOnOrdinaryRoomWithGeometry A O R.retainedJoins model range angle)
      (WorkingCuts.onAngleCeiling cuts model)
      (fun i => flagOnOrdinaryRoomWithGeometry A O R.retainedJoins model range angle i (seed i))
      growth source join := by
  dsimp only
  let range := PacketFamilyOrdinaryRange.of_box_subset A R.ordinary Subset.rfl
  obtain ⟨answer, precision, cutoffs, family, planned, grows, far, common, targets, losses⟩ := reply
  let reply' := responseOnOrdinaryRoomWithGeometry range R.retainedJoins model angle (fun _ h => h) answer
  have receipts := responseOnOrdinaryRoomWithGeometry_forward range R.retainedJoins model angle
    (fun _ h => h) answer targets losses
  refine ⟨reply', precision, ?_, ?_, planned, fun Q held => ?_, far, common, receipts.1, receipts.2⟩
  · intro q
    exact cutoffs (originalIndex (range.on_response answer) R.retainedJoins model (angle.on_response answer) q)
  · have moved (B : ControlledPacketTests F b R ι) (eq : B = A)
        (r : PacketFamilyOrdinaryRange B R.ordinary) (bound : PacketFamilyJoinCeilings B model) :
        packetFamilyOnOrdinaryRoomWithGeometry B R.ordinary R.retainedJoins model r bound =
          packetFamilyOnOrdinaryRoomWithGeometry A R.ordinary R.retainedJoins model range angle := by
      subst eq
      rfl
    exact moved _ family _ _
  · let demand := requestOnOrdinaryRoomWithGeometry Q Q.ordinary Q.retainedJoins R
    have paid : demand.Refines R := by
      obtain ⟨labels, joins, words, uses, side, _, transitions, normalizations, jet, taylor, backstep,
        smaller, larger, domains⟩ := held
      exact ⟨labels, joins, words, uses, side, fun _ => le_rfl, transitions, normalizations, jet, taylor,
        backstep, smaller, larger, domains⟩
    have growthShape : demand.SameGrowthShape Q := ⟨rfl, rfl, rfl, rfl⟩
    exact labelGrowthOnOrdinaryRoomWithGeometry (range.on_response answer) R.retainedJoins model
      (angle.on_response answer)
      (PacketLabelGrowth.of_sameShape growthShape.symm ((shape _ _ growthShape) ▸ grows demand paid))

#print axioms ScalarReplyWithCutoffs.onAngleCeiling

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
