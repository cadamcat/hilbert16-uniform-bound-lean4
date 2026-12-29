import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.RoomFamily
/-! # The provisional family over the trials of a chart over a sheet room

A core of the graph over a sheet room has the logarithms of the context pulled back along the band sheets, a real room
inside the sheet room, the tag of the graph as real determination and the real backgrounds of the wide frame at the
wide branch. Families whose real inputs lie in its room, with its real backgrounds as references, are families of the
graph over the sheet room; so the provisional family over its trials is served by the graph. The wide chart of the
solved slots is such a core over the whole wide room.
Source: `02-flags.tex:289–364,581–697,729–835`; `04-calculus.tex:46–77,223–241,663–694,795–855`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {T₀ : Type} {n₀ : ℕ} {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- A core of the graph over a sheet room: the pulled logarithms of the context, a real room inside the sheet room, the
tag of the graph as real determination and the real backgrounds of the wide frame at the wide branch.
Source: `04-calculus.tex:95–127,223–241,675–687,795–811`. -/
structure RoomSlot (σ : G.SheetRoom) (Z : PacketCore G.graph.Lift F n b) : Prop where
  logarithm : ∀ sign band l, LocalLiftedInclusion (Z.logarithm sign band l)
    ((G.graph.atDepth sign band.castSucc).pullback G.graph.erase (S.context.logarithm sign band l))
  room : Z.realDomain ⊆ σ.realDomain
  lift : ∀ x ∈ Z.realDomain, Z.realLift x = ((G.tag, none) : PathLift Tag k)
  background : ∀ x ∈ Z.realDomain, Z.realBackgroundFunction x =
    W.chart.realBackgroundFunction (realOrdinaryGraphInput x (G.wide.value x))

/-- The wide chart of the solved slots is a core of the graph over the whole wide room. -/
theorem wideChartCore_roomSlot : G.RoomSlot G.wideSheetRoom G.wideChartCore where
  logarithm sign band l := by
    show LocalLiftedInclusion
      ((G.graph.atDepth sign band.castSucc).pullback G.graph.erase (W.chart.logarithm sign band l)) _
    rw [W.logarithm]
    exact Stage.LocalLiftedInclusion.self _
  room _ hy := ⟨hy.1, mem_univ _, hy.2⟩
  lift _ _ := rfl
  background _ _ := rfl

/-- A family whose real inputs lie in the real room of a core over a sheet room, with the real backgrounds of that core
as references, is a family of the graph over the sheet room. Source: `04-calculus.tex:36–57,223–241,795–811`. -/
theorem family_of_room {σ : G.SheetRoom} {Z : PacketCore G.graph.Lift F n b} (slot : G.RoomSlot σ Z)
    {R : PacketRequest m n k b} {κ : Type} (B : ControlledPacketTests F b R κ)
    (tuned : ∀ a, TunedFreeRules (B.test a).path)
    (real : ∀ a (t : ℝ), (B.test a).workingAnchor - R.backstep ≤ t →
      packetRealSourcePath (B.test a) t ∈ Z.realDomain ∧
        (B.test a).path.referenceBackground t = Z.realBackgroundFunction (packetRealSourcePath (B.test a) t))
    (angular : B.InAngularRooms) (taylor : Nonempty (OrdinaryTaylorControl B R.taylorOrder))
    (powers : ∀ a, (B.test a).geometry.sidePower ≤ G.outer) : G.RoomFamily σ B where
  tuned := tuned
  references a t cut _ := by
    rw [(real a t cut.le).2]
    exact slot.background _ (real a t cut.le).1
  free a t cut := (slot.room (real a t cut).1).2.1
  angular := angular
  taylor := taylor
  powers := powers

end SheetGraph

end Hilbert16.CleanRoom
