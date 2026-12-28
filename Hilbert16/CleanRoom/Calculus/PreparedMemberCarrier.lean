import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.PreparedSheetSelectionReserve
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomTrials
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The carried family at a prepared solved answer

The restricted slot carries the wide real backgrounds at each of
its real parameters. Its test families can therefore be used in the
wide sheet room with the same free paths, Taylor data and power.
Source: `04-calculus.tex:42–77,675–687,795–855`.
-/
set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {X : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  (G : SheetGraph X L weight)
  {C' : PacketCore G.graph.Lift F n b} (V' : ServedChart C')

/-- The selected solved chart gives the wide reference and every
family receipt used in preparing its real and complex sheet points. -/
theorem preparedMemberFamily_of_roomSlot
    (slot : G.RoomSlot G.wideSheetRoom V'.chart) (power : V'.power ≤ G.outer)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    (angular : A.InAngularRooms) (carried : V'.carrier.Carries A) :
    G.RoomFamily G.wideSheetRoom A ∧ FrameReferences G.wideChartCore A := by
  have refs : FrameReferences G.wideChartCore A := by
    intro i t cut
    obtain ⟨inRoom, background⟩ := carried.references i t cut
    refine ⟨G.wideSheetRoom.wide (slot.room inRoom), ?_⟩
    exact background.trans (slot.background _ inRoom)
  refine ⟨{
    tuned := fun i => (carried.tuned i).tuned
    references := fun i t cut _ => (refs i t cut).2
    free := fun _ _ _ => mem_univ _
    angular := angular
    taylor := carried.taylor
    powers := fun i => ?_ }, refs⟩
  exact (carried.side_power i).trans power

/-- Choose the graph box for a finite set of trial patches by taking
the complex points whose real ordinary coordinates lie in it. -/
theorem exists_preparedMemberRoomBox {U : Set (Space n)} (opened : IsOpen U) (inU : b ∈ U) :
    ∃ near : Set (ComplexSpace n), IsOpen near ∧ Blueprint.complexify b ∈ near ∧
      ∀ R : PacketRequest m n k b, R.ordinary.larger ⊆ near → G.RoomBox G.wideSheetRoom R U := by
  let real : ComplexSpace n → Space n := fun z i => (z i).re
  have continuous : Continuous real := continuous_pi fun i => Complex.continuous_re.comp (continuous_apply i)
  refine ⟨real ⁻¹' (U ∩ G.box), (opened.inter G.box_open).preimage continuous, ?_, ?_⟩
  · change real (Blueprint.complexify b) ∈ U ∩ G.box
    simpa [real, Blueprint.complexify] using (show b ∈ U ∩ G.box from ⟨inU, G.box_contains⟩)
  · intro R fit x hx
    have inside := fit hx
    change real (Blueprint.complexify x) ∈ U ∩ G.box at inside
    simpa [real, Blueprint.complexify, SheetGraph.wideSheetRoom] using inside

#print axioms preparedMemberFamily_of_roomSlot
#print axioms exists_preparedMemberRoomBox

end Hilbert16.CleanRoom.Series
