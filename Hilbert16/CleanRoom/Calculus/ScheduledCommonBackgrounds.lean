import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ChartFrameServed
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.RealNeighbourhoods
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomTrials
import Hilbert16.CleanRoom.Calculus.ScheduledCommonPoints
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedSlotWindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
/-! # The common background neighborhood at a solved slot

Intersect the ordinary domain of the recut with the old neighborhood
once. Every order of the real branch then uses the same smaller
ordinary room of the graph.
Source: `04-calculus.tex:46–77,223–241,663–694,795–869,943–967`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SheetGraph

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination JointGrowth

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ} (G : SheetGraph X L weight)

theorem commonBackgrounds (points : X.square.CommonPointReads)
    {σ : G.SheetRoom} {Z : PacketCore G.graph.Lift F n b} (slot : G.RoomSlot σ Z)
    {near : Set (ComplexSpace (n + q))} (room : RealNeighbourhood W.chart near)
    (old : ∀ J, WindowBackgroundsIn W.chart near J) :
    ∃ U : Set (ComplexSpace n), RealNeighbourhood Z U ∧ ∀ J, WindowBackgroundsIn Z U J := by
  let D := recut W.chart _ _ X.inside
  let U := near ∩ {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ D.ordinaryDomain}
  have own := realPart_neighbourhood D.ordinaryDomain_open D.ordinary_contains
  have real : RealNeighbourhood D U :=
    ⟨room.opened.inter own.1, ⟨room.contains, own.2.1⟩, fun x hx => own.2.2 x hx.2⟩
  have sub : D.freeDomain ⊆ W.chart.freeDomain := by
    intro x hx
    have oldInput := X.inside.2.2.2 ((D.real_domain_product (Fin.append (Fin.append b u) x)).mpr
      ⟨by simpa only [Fin.append_left] using D.ordinary_contains,
        by simpa only [Fin.append_right] using hx⟩)
    simpa only [Fin.append_right] using ((W.chart.real_domain_product _).mp oldInput).2
  have squareRoom : RealNeighbourhood X.square.context U := by rw [X.context]; exact real
  have squareBounds (J : ℕ) : WindowBackgroundsIn X.square.context U J := by
    rw [X.context]
    exact (old J).of_subroom real inter_subset_left sub
      (fun x hx => realBackground_of_frame (C := W.chart) (D := D) rfl rfl X.inside.2.2.2 hx)
  have source : Z.realDomain ⊆ G.room.problem.sourceDomain := fun y hy => σ.source (slot.room hy)
  have freeInside : Z.freeDomain ⊆ X.square.context.freeDomain := by
    intro p hp
    have hy : Fin.append b p ∈ Z.realDomain :=
      (Z.real_domain_product _).mpr ⟨by simpa only [Fin.append_left] using Z.ordinary_contains,
        by simpa only [Fin.append_right] using hp⟩
    have src := source hy
    have input := G.room.context_room (Fin.append b p) src _ (G.room.root_room G.wide src)
    simpa only [realOrdinaryGraphInput, packetFreeInput, Fin.append_right] using
      ((X.square.context.real_domain_product _).mp input).2
  refine points.backgrounds squareRoom S.contextData.regime G.room G.wide Z source freeInside (fun x hx => ?_) squareBounds
  rw [slot.background x hx, X.context]
  rfl

#print axioms commonBackgrounds

end Hilbert16.CleanRoom.SheetGraph
