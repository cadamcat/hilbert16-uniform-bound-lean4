import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledCommonFrame
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.ScheduledListRuleReply
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInduction
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledSweptList
import Hilbert16.CleanRoom.Calculus.ScheduledUnreservedClasses
import Hilbert16.CleanRoom.Calculus.WindowBoundedOrders
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.WeightedCurves.SweptListAnswers
import Hilbert16.RequestRooms.AngularRooms
/-! # The initial chart at each working side power

Use the same finite list at each smaller power. The native histories
are selected for that power, while the coherence order, real chart
and marked determinations are unchanged. A subsequent analytic step
can thus obtain its cleanup from the wider chart and its ordinary
operands at the chosen working power.
Source: `03-separation.tex:91–112,142–147,191–205`,
`04-calculus.tex:34–77,223–241,407–432,494–537,662–694,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint JointGrowth JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)} {order : ℕ}
  {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}
  {p : ℝ} (low : 2 < p) (high : p ≤ V.power)

namespace JointGrowth

theorem ListAnswers.ShortSourceFloor.atPower {S : ListAnswers V Y G} {a : S.Answer} {r : ℝ}
    (paid : S.ShortSourceFloor a r) : (S.atPower low high).ShortSourceFloor a r := by
  intro u index on ι A angular carried
  exact paid index on ι A angular (V.carries_of_atPower low high carried)

theorem ListAnswers.MeasuredInitial.atPower {S : ListAnswers V Y G}
    (measured : S.MeasuredInitial) : (S.atPower low high).MeasuredInitial := by
  intro R
  obtain ⟨ceiling, room, bound, model, floor, pos, opened, centre, floor0, select⟩ := measured R
  refine ⟨ceiling, room, bound, model, floor, pos, opened, centre, floor0, ?_⟩
  intro Q same under
  obtain ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, paid⟩ := select Q same under
  exact ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, paid.atPower low high⟩

theorem ListAnswers.MeasuredLater.atPower {S : ListAnswers V Y G}
    (measured : S.MeasuredLater) : (S.atPower low high).MeasuredLater := by
  intro a P some on R₀ T
  obtain ⟨bound, floor, pos, select⟩ := measured a P some on R₀ T
  refine ⟨bound, floor, pos, ?_⟩
  intro R joins same jet taylor advance
  obtain ⟨x, selected, paid, bounds⟩ := select R joins same jet taylor advance
  exact ⟨x, ⟨selected.1, selected.2⟩, paid.atPower low high, bounds⟩

theorem MeasuredSweptList.atPower (law : MeasuredSweptList V near order Y) :
    MeasuredSweptList (V.atPower p low high) near order Y := by
  obtain ⟨G, shape, S, short, initial, later⟩ := law.selected
  obtain ⟨depth, cap, pos, through⟩ := law.one
  have one : OneCeilingRooms (V.atPower p low high) near := by
    refine ⟨depth, cap, pos, fun T => ?_⟩
    obtain ⟨jets, serve⟩ := through T
    exact ⟨jets, fun t lt le => serve t lt (le.trans high)⟩
  have service : RoomService (V.atPower p low high) near :=
    ⟨law.finite.service.neighbourhood, law.finite.service.slow, one⟩
  have shorter : (S.atPower low high).ShortWindows :=
    ⟨short.fits, short.orders, fun a _ index on ι A angular carried =>
      short.reply a index on ι A angular (V.carries_of_atPower low high carried)⟩
  obtain ⟨ray, common⟩ := law.common
  exact ⟨⟨service, law.finite.background_marks, law.finite.marks,
    ⟨ReadsAtMarks.atPower low high law.finite.reads.1, fun i => ReadsAtMarks.atPower low high (law.finite.reads.2 i)⟩,
    law.finite.coherent, ⟨G, shape, ⟨S.atPower low high⟩⟩, law.finite.inside, law.finite.zero_pruned⟩,
    one, law.windows.atPower low high, law.backgroundJets, ⟨ray, fun t lt le => common t lt (le.trans high)⟩,
    law.regime, law.frame, G, shape, S.atPower low high, shorter, initial.atPower low high, later.atPower low high⟩

#print axioms MeasuredSweptList.atPower

end JointGrowth

namespace Route

/-- The ordinary neighborhood, ray depth and angular ceilings of the
chart precede the choice of derivative words. At each power the
listed sources then have their own working rooms and histories. -/
structure SourcedAtPowers (V : ServedChart C) (order : ℕ) (Y : Fin v → FrameAtom C) : Prop where
  common : ∃ U, CommonFrameRooms V U
  charts : ∀ (p : ℝ) (low : 2 < p) (high : p ≤ V.power), ∃ area,
    Nonempty (ScheduledSourcedChart (V.atPower p low high) area order Y)

theorem SourcedAtPowers.full (h : SourcedAtPowers V order Y) :
    ∃ area, Nonempty (ScheduledSourcedChart V area order Y) :=
  h.charts V.power V.room le_rfl

theorem SourcedAtPowers.atPower (h : SourcedAtPowers V order Y) :
    SourcedAtPowers (V.atPower p low high) order Y :=
  ⟨by
    obtain ⟨U, fixed⟩ := h.common
    exact ⟨U, fixed.atPower low high⟩, fun t lt le => h.charts t lt (le.trans high)⟩

theorem _root_.Hilbert16.CleanRoom.JointGrowth.MeasuredSweptList.sourcedAtPowers
    (law : MeasuredSweptList V near order (fun _ : Fin 1 => FrameAtom.context C))
    (positive : C.tree.array.IsPositive) :
    SourcedAtPowers V order (fun _ : Fin 1 => FrameAtom.context C) :=
  ⟨⟨near, law.commonFrame⟩, fun _ small le => ⟨_, (law.atPower small le).sourcedScalarInduction positive⟩⟩

#print axioms SourcedAtPowers.atPower
#print axioms SourcedAtPowers.full
#print axioms MeasuredSweptList.sourcedAtPowers

end Route
end Hilbert16.CleanRoom
