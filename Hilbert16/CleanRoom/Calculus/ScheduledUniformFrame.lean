import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListFrame
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReplyTransport
import Hilbert16.CleanRoom.Calculus.ScheduledRequestAngles
import Hilbert16.CleanRoom.Calculus.ScheduledUniformFloors
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The common source bounds on a change of head

Changing the first member within the same frame leaves the working
answers, ordinary rooms and trial bounds unchanged.
Source: `04-calculus.tex:34–77,199–241,905–953,1068–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.Series

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C D : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {S : PreparedListAnswerData V Y G}

theorem FullFloor.sameFrame {a : S.Answer} {part : Set (Fin v)} {r : ℝ} {pos : 0 < r}
    (paid : S.FullFloor a part r pos) (frame : Series.SameFrame C D) :
    (S.sameFrame frame).FullFloor a part r pos :=
  fun family => RepliesAtControls.sameFrame (S := S) (a := a)
    (controls := ⟨r, pos, V.power, V.room, le_rfl⟩) (family := family) (part := part) frame (paid family)

theorem UniformFloors.sameFrame (floors : S.UniformFloors) (frame : Series.SameFrame C D) :
    (S.sameFrame frame).UniformFloors where
  initial R := by
    obtain ⟨cls, r, pos, select⟩ := floors.initial R
    refine ⟨⟨cls.ceiling, cls.ceiling_positive, cls.room, cls.room_open, cls.room_contains, cls.orderBound,
      cls.model, cls.reserveBound, cls.reserve_nonnegative, cls.select⟩, r, pos, ?_⟩
    intro Q same under
    obtain ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, reserve, floor⟩ := select Q same under
    exact ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, reserve, fun h => (floor h).sameFrame frame⟩
  later a part some on R₀ T := by
    obtain ⟨bound, r, pos, select⟩ := floors.later a part some on R₀ T
    refine ⟨bound, r, pos, ?_⟩
    intro R joins items jet taylor advance held entries
    obtain ⟨next, selected, floor, bounded⟩ := select R joins items jet taylor advance held entries
    exact ⟨next, selected, floor.sameFrame frame, bounded⟩

#print axioms UniformFloors.sameFrame

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData
