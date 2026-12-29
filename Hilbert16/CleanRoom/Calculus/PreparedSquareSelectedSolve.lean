import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClassDefs
import Hilbert16.CleanRoom.Calculus.PreparedRecorded
import Hilbert16.CleanRoom.Calculus.PreparedSquareGraphSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.ListedPower
/-! # The prepared solve on one marked graph of a regular square -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.CleanRoom.PacketFormula Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {oldLater : PacketRequest m (n + q) k (Fin.append b u) → PacketRequest m (n + q) k (Fin.append b u) → Prop}
  {newLater : PacketRequest m n k b → PacketRequest m n k b → Prop}

/-- The marked graph and its comparison computed on the stored chart. -/
structure PreparedSquareSheetSelection (V : ServedChart S.context) (weight : ℝ) where
  square : WideSquare S V.toWideChart
  terminal : OrdinaryImplicitLimit P
  sheets : SheetGraph square terminal weight
  reads : square.square.OneRoomReads
  power : sheets.power = V.power
  mark : sheets.old = V.mark
  order : V.order ≤ sheets.order
  comparison : WindowComparisonGraph sheets.graph

/-- Select the marked graph and its comparison from the same
native equation replies.
Source: `04-calculus.tex:42–77,199–241,663–694,795–1004`. -/
theorem nonempty_preparedSquareSheetSelection_of_selectedReplies
    {V : ServedChart S.context} {near : ℕ → Set (ComplexSpace (n + q))}
    (services : ReserveDraft.PreparedRoomServices V near) {weight : ℝ} (weight0 : 0 ≤ weight)
    {depth : RayDepth V.chart}
    (frames : NativeWindowFrameClasses V.toWideChart V.mark V.order V.power depth)
    (datum : ∀ c, PacketData (S.tuple.core c))
    (supply : ∀ c, RoomComplexPathSupply (S.tuple.core c) (datum c))
    (full : ∀ c, FullForwardData (datum c))
    (carrier : ∀ c (Q : PacketRequest m (n + q) k (Fin.append b u)) {ι : Type}
      (B : ControlledPacketTests F (Fin.append b u)
        (((datum c).plan Q).working.familyAdmission ((datum c).familyReserve Q)
          ((datum c).familyReserve_nonnegative Q)) ι),
      ChartCarries V.chart V.power B → (datum c).carrier.Carries B)
    (native : ∀ c, SelectedBoundedPreparedRepliesInReservedClasses (datum c) (supply c) V.mark) :
    Nonempty (PreparedSquareSheetSelection V weight) := by
  obtain ⟨X, L, G, _, reads, power, marks, order, comparison⟩ :=
    exists_sheetGraph_comparison_of_selectedBoundedReplies services weight0 frames datum supply full carrier native 0
  exact ⟨⟨X, L, G, reads, power, marks, order, comparison⟩⟩

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
