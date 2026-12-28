import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListFrame
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListPower
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListRecut
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedFrameAnswers
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
import Hilbert16.CleanRoom.Tools.JointLawListRecut
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.OrdinaryPacketPackages.Restriction.Bounds
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OrdinaryPacketPackages.Restriction.Evaluation
import Hilbert16.RequestRooms.AngularRooms
/-! # Transport of the precision of the selected reply -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.Series
open private productOfInside from Hilbert16.CleanRoom.Tools.JointLawGrowthRecut

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C D : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {S : PreparedListAnswerData V L G}
  {part : Set (Fin v)} {family : ScheduledFamilyBounds m} {controls : ScheduledReplyControls V}

/-- Rebase the exact short reply with its source precision and side power. -/
theorem PreparedListAnswerData.RepliesAtControls.sameFrame (frame : SameFrame C D)
    {a : S.Answer} (reply : S.RepliesAtControls a part family controls) :
    (S.sameFrame frame).RepliesAtControls a part family
      ⟨controls.sourcePrecision, controls.sourcePrecision_positive, controls.power,
        controls.power_gt_two, controls.power_le⟩ := by
  intro u index on subset ι reference within angular carried A seed lifts δ positive
  have original := (ServedChart.carrier_carries (V.atPower controls.power controls.power_gt_two controls.power_le)).mpr
    (frame.carries ((ServedChart.carrier_carries
      (frame.chart (V.atPower controls.power controls.power_gt_two controls.power_le))).mp carried))
  obtain ⟨J, paid, bounds⟩ := reply index on subset ι reference within angular original seed lifts δ positive
  exact ⟨frame.ownEstimates J, paid, bounds⟩

/-- At a smaller chart power, the same answers pay their original floor on
the families admitted at the minimum of the two powers. -/
theorem PreparedListAnswerData.RepliesAtControls.atPower {p : ℝ} (low : 2 < p) (high : p ≤ V.power)
    {a : S.Answer} (reply : S.RepliesAtControls a part family controls) :
    (S.atPower low high).RepliesAtControls a part family
      ⟨controls.sourcePrecision, controls.sourcePrecision_positive, min controls.power p,
        lt_min controls.power_gt_two low, min_le_right _ _⟩ := by
  intro u index on subset ι reference within angular carried A seed lifts δ positive
  exact reply index on subset ι reference within angular
    ((V.atPower controls.power controls.power_gt_two controls.power_le).carries_of_atPower
      (lt_min controls.power_gt_two low) (min_le_left _ _) carried) seed lifts δ positive

/-- Recut one reply without choosing new estimates or changing its
precision, side power or literal working cuts. -/
theorem PreparedListAnswerData.RepliesAtControls.recut {U : Set (Space n)} {X : Set (Space k)}
    (context : Inside C U X) (inside : ∀ e, Inside (L e).core U X) (nonempty : X.Nonempty)
    {a : (S.recut context inside nonempty).Answer} (reply : S.RepliesAtControls a.val part family controls) :
    (S.recut context inside nonempty).RepliesAtControls a part family
      ⟨controls.sourcePrecision, controls.sourcePrecision_positive, controls.power,
        controls.power_gt_two, controls.power_le⟩ := by
  intro u index on subset ι reference within angular carried A seed lifts δ positive
  let room (e : Fin v) := productOfInside (inside e) nonempty
  have lift := reply index on subset ι reference within angular
    ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
    (fun e i => (room (index e)).ofFlagEval (seed e i)) lifts δ positive
  obtain ⟨J, paid, keptLift, cutoff, cuts, background, grows, far, common, ready, column⟩ := lift
  refine ⟨J.product (productOfInside context nonempty) (fun e => room (index e)) (fun _ => rfl),
    paid, keptLift, cutoff, cuts, background, fun e Q small => (room (index e)).toLabelGrowth (grows e Q small),
    far, common, ready, ?_⟩
  intro e i t after target good
  have safe := column e i t after target good
  exact ⟨safe.growth, safe.entering, safe.background_growth, safe.background_entering⟩

#print axioms PreparedListAnswerData.RepliesAtControls.sameFrame
#print axioms PreparedListAnswerData.RepliesAtControls.atPower
#print axioms PreparedListAnswerData.RepliesAtControls.recut

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
