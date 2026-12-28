import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionInitial
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledListRuleReply
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedAnnouncements
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedLaterOnCoveredRoom
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.ScheduledRequestAngles
import Hilbert16.CleanRoom.Calculus.ScheduledUnreservedClasses
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
/-! # Source floors carried by a finite list construction

The primitive estimates fix a positive source floor on each finite
inventory. The same floor applies to the actual trials, whose
quantitative bounds may be known only after the chart is fixed.
Source: `03-separation.tex:91–112,142–147,191–205`,
`04-calculus.tex:34–77,101–127,407–429,795–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {S : PreparedListAnswerData V Y G}

theorem _root_.Hilbert16.Blueprint.HeldItemsCovered.of_joinless {R Q : PacketRequest m n k b}
    (free : R.retainedJoins = ∅) : HeldItemsCovered R Q :=
  (HeldDemandsKept.of_joinless (R := R) (Q := Q) free).items

theorem _root_.Hilbert16.Blueprint.HeldEntryPrefixes.of_joinless {R Q : PacketRequest m n k b}
    (free : R.retainedJoins = ∅) : HeldEntryPrefixes R Q :=
  (HeldDemandsKept.of_joinless (R := R) (Q := Q) free).entries

def PreparedListAnswerData.UniformFloors.schedule (h : S.UniformFloors) :
    ScheduledPreparedListAnswers V Y G where
  toPreparedListAnswerData := S
  initial R := ⟨(h.initial R).choose⟩
  later a part R some on advance held := by
    obtain ⟨_, _, _, read⟩ := h.later a part some on R (max R.controls.jetOrder R.controls.taylorOrder)
    obtain ⟨next, selected, _⟩ := read R rfl (fun _ _ => rfl) (le_max_left _ _) (le_max_right _ _) advance (fun e he => (held e he).items)
      (fun e he => (held e he).entries)
    exact ⟨next, selected.scheduled⟩
  later_bounded a part some on free R₀ T := by
    obtain ⟨bound, _, _, read⟩ := h.later a part some on R₀ T
    refine ⟨bound, fun R same items jet taylor advance => ?_⟩
    obtain ⟨next, selected, _, bounded⟩ := read R same items jet taylor advance
      (fun _ _ => HeldItemsCovered.of_joinless free)
      (fun _ _ => HeldEntryPrefixes.of_joinless free)
    exact ⟨next, selected.scheduled, bounded.1⟩

theorem PreparedListAnswerData.UniformFloors.announces {A : ScheduledPreparedListAnswers V Y G}
    (h : A.toPreparedListAnswerData.UniformFloors) : A.AnnouncesControls where
  initial R family := by
    obtain ⟨cls, r, pos, read⟩ := h.initial R
    refine ⟨cls, ⟨r, pos, V.power, V.room, le_rfl⟩, ?_⟩
    intro Q same under
    obtain ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, reserve, floor⟩ :=
      read Q same.toSameBeforeCeiling under
    exact ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, reserve, floor False.elim family⟩
  held a part R some on family := by
    obtain ⟨_, r, pos, later⟩ := h.later a part some on R (max R.controls.jetOrder R.controls.taylorOrder)
    refine ⟨⟨r, pos, V.power, V.room, le_rfl⟩, (A.working a).controls.maximumJoinEpsilon,
      (A.working a).controls.maximumJoinEpsilon_positive, fun _ _ => le_rfl, ?_⟩
    intro Q items same _ extension held
    obtain ⟨next, selected, paid, _⟩ := later Q same.retainedJoins (fun e _ => congrFun items e)
      (same.jetOrder.le.trans (le_max_left _ _)) (same.taylorOrder.le.trans (le_max_right _ _)) extension (fun e he => (held e he).items)
      (fun e he => (held e he).entries)
    exact ⟨next, selected.scheduled, paid family⟩
  joinless a part some on free R₀ T family := by
    obtain ⟨bound, r, pos, later⟩ := h.later a part some on R₀ T
    refine ⟨bound, ⟨r, pos, V.power, V.room, le_rfl⟩, ?_⟩
    intro R same items jet taylor advance
    obtain ⟨next, selected, paid, bounded⟩ := later R same.retainedJoins items jet taylor advance
      (fun _ _ => HeldItemsCovered.of_joinless free)
      (fun _ _ => HeldEntryPrefixes.of_joinless free)
    exact ⟨next, selected.scheduled, bounded.1.1, bounded.1.2, paid family⟩

theorem _root_.Hilbert16.CleanRoom.JointGrowth.ListAnswers.uniformFloors
    (A : JointGrowth.ListAnswers V Y G) (first : A.MeasuredInitial) (later : A.MeasuredLater) :
    (ListAnswers.withPreparedReply A).answerData.UniformFloors where
  initial R := by
    obtain ⟨ceiling, room, bound, model, r, low, opened, centre, pos, serve⟩ := first R
    let cls : ScheduledInitialClass (ListAnswers.withPreparedReply A).answerData R :=
      ⟨ceiling, low, room, opened, centre, bound, model, 0, le_rfl, by
        intro Q same below
        obtain ⟨a, W, on, common, advances, joins, fits, jets, taylor, shaped, _⟩ := serve Q same below
        exact ⟨a, W, on, common, advances, joins, fits, jets, taylor, shaped, le_rfl⟩⟩
    refine ⟨cls, r, pos, ?_⟩
    intro Q same below
    obtain ⟨a, W, on, common, advances, joins, fits, jets, taylor, shaped, paid⟩ := serve Q same below
    exact ⟨a, W, on, common, advances, joins, fits, jets, taylor, shaped, le_rfl, fun _ => paid.replies pos univ⟩
  later a part some on R₀ T := by
    obtain ⟨bound, r, pos, serve⟩ := later a part some on R₀ T
    refine ⟨bound, r, pos, ?_⟩
    intro R joins items jet taylor advance _ _
    obtain ⟨next, selected, paid, bounded⟩ := serve R joins items jet taylor advance
    exact ⟨next, selected, paid.replies pos part, bounded, Nat.cast_nonneg bound⟩

#print axioms PreparedListAnswerData.FullFloor.mono
#print axioms PreparedListAnswerData.UniformFloors.schedule
#print axioms PreparedListAnswerData.UniformFloors.announces
#print axioms JointGrowth.ListAnswers.uniformFloors

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
