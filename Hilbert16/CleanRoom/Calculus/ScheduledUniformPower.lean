import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListPower
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.ScheduledRequestAngles
import Hilbert16.CleanRoom.Calculus.ScheduledUniformFloors
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.RequestRooms.AngularRooms
/-! # The common precision on a restricted trial chart

The same inventories, selected answers, and source bounds serve both
the cleanup chart and the smaller power used for the sheet trials.
Source: `04-calculus.tex:34–77,223–241,407–429,795–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {S : PreparedListAnswerData V Y G} {p : ℝ}

theorem FullFloor.atPower {a : S.Answer} {part : Set (Fin v)} {r : ℝ} {pos : 0 < r}
    (paid : S.FullFloor a part r pos) (low : 2 < p) (high : p ≤ V.power) :
    (S.atPower low high).FullFloor a part r pos := by
  intro family w idx on active ι reference within angular carried
  exact paid family idx on active ι reference within angular
    ⟨carried.tuned, fun i => (carried.side_power i).trans high, carried.references, carried.taylor⟩

theorem UniformFloors.atPower (floors : S.UniformFloors) (low : 2 < p) (high : p ≤ V.power) :
    (S.atPower low high).UniformFloors where
  initial R := by
    obtain ⟨cls, r, pos, select⟩ := floors.initial R
    refine ⟨⟨cls.ceiling, cls.ceiling_positive, cls.room, cls.room_open, cls.room_contains, cls.orderBound,
      cls.model, cls.reserveBound, cls.reserve_nonnegative, cls.select⟩, r, pos, ?_⟩
    intro Q same under
    obtain ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, reserve, floor⟩ := select Q same under
    exact ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, reserve, fun h => (floor h).atPower low high⟩
  later a part some on R₀ T := by
    obtain ⟨bound, r, pos, select⟩ := floors.later a part some on R₀ T
    refine ⟨bound, r, pos, ?_⟩
    intro R joins items jet taylor advance held entries
    obtain ⟨next, selected, floor, bounded⟩ := select R joins items jet taylor advance held entries
    exact ⟨next, selected, floor.atPower low high, bounded⟩

#print axioms FullFloor.atPower
#print axioms UniformFloors.atPower

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData
