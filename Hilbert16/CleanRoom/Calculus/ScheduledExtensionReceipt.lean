import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularListPrecision
import Hilbert16.CleanRoom.Calculus.AngularOperandPrecisionTransport
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.OperandRulePrecision
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionData
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionInitial
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionLater
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionWindows
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredReply
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedAnnouncements
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.ScheduledRequestAngles
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.RequestRooms.AngularRooms
/-! # Announcing controls before the first contour of an extended list

The ordinary room, derivative demands and required side weight of the
operand are fixed first. A numerical answer at the same side weight
and backstep reads the precision announced by that operand class.
Source: `03-separation.tex:91–112,142–172,191–205`;
`04-calculus.tex:34–77,223–241,291–313,356–432,505–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint ReserveDraft

variable {Tag : Type} {m n k v w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C} {g : PacketRequest m n k b → ℝ}

theorem ReserveDraft.ScheduledInitialClass.SelectsAt.selectsWith
    {S : PreparedListAnswerData V Y G} {R : PacketRequest m n k b}
    {cls : ScheduledInitialClass S R} {family : ScheduledFamilyBounds m} {controls : ScheduledReplyControls V}
    (paid : cls.SelectsAt family controls) :
    cls.SelectsWith (fun a => S.RepliesAtControls a univ family controls) := by
  intro Q same below
  by_cases fixed : R.SameExceptAngles Q
  · obtain ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, reserve, read⟩ :=
      paid Q fixed below
    exact ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, reserve, fun _ => read⟩
  · obtain ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, reserve⟩ :=
      cls.select Q same below
    exact ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, reserve, fun eq => (fixed eq).elim⟩

namespace ListRule

variable (rule : ListRule V Y G Z g) (S : PreparedListAnswerData V Y G) (place : Fin w → Option (Fin v))

/-- The selected estimates of each active operand suffice at a common
power and precision fixed before selecting the numerical family. -/
def TransfersControls : Prop :=
  ∀ (family : ScheduledFamilyBounds m) (controls : ScheduledReplyControls V),
    ∃ next : ScheduledReplyControls V, ∀ (a : ScheduledLongAnswer S w) (part : Set (Fin w)),
      S.RepliesAtControls a.inner (rule.reads place part) family controls →
      (rule.extendScheduledData S place).RepliesAtControls a part family next

theorem numericalInitial (numeric : rule.Numerical)
    (transfer : rule.TransfersControls S place)
    (initial : ∀ R (family : ScheduledFamilyBounds m), ∃ (cls : ScheduledInitialClass S R)
      (controls : ScheduledReplyControls V), cls.SelectsAt family controls)
    (R : PacketRequest m n k b) (family : ScheduledFamilyBounds m) :
    ∃ (cls : ScheduledInitialClass (rule.extendScheduledData S place) R)
      (controls : ScheduledReplyControls V), cls.SelectsAt family controls := by
  obtain ⟨need, lift⟩ := rule.scheduledInitialWith S place R
  obtain ⟨inner, controls, paid⟩ := initial need family
  obtain ⟨cls, _, _, serve⟩ := lift inner _ paid.selectsWith
  obtain ⟨next, extend⟩ := transfer family controls
  refine ⟨cls, next, ?_⟩
  intro Q fixed below
  obtain ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, reserve, read⟩ :=
    serve Q fixed.toSameBeforeCeiling below
  refine ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, reserve, extend a univ ?_⟩
  intro t index used _ ι T within angular carried
  exact read fixed numeric index used (subset_univ _) ι T within angular carried

end ListRule

theorem OperandMap.transfersControls {x : Fin v} (f : OperandMap (Y x) Z) (S : PreparedListAnswerData V Y G)
    (shape : ∀ Q Q', Q.SameGrowthShape Q' → G x Q = G x Q')
    (factor : ℝ) (positive : 0 < factor)
    (estimates : f.EstimatesWithPrecision (fun _ _ source join source' join' =>
      factor * source ≤ source' ∧ join' = join))
    (place : Fin w → Option (Fin v)) :
    (f.rule (V := V) G shape).TransfersControls S place := by
  let rule := f.rule (V := V) G shape
  let precision : rule.ReplyPrecision := fun _ _ source join => (factor * source (), join ())
  have reply : rule.ReplyWithPrecision precision :=
    f.rule_replyWithPrecision G shape (fun _ _ => factor) (fun _ _ => positive.le) (@estimates)
  intro family controls
  let next := min controls.sourcePrecision (factor * controls.sourcePrecision)
  have lower : 0 < next := lt_min controls.sourcePrecision_positive (mul_pos positive controls.sourcePrecision_positive)
  refine ⟨{ controls with sourcePrecision := next, sourcePrecision_positive := lower }, fun a part paid => ?_⟩
  apply rule.scheduledRepliesAtControls S place (precision := precision) (@reply) a part paid next lower
  intro e _
  cases place e with
  | none => exact min_le_right _ _
  | some i => exact min_le_left _ _

#print axioms ListRule.numericalInitial
#print axioms OperandMap.transfersControls

end Hilbert16.CleanRoom.JointGrowth
