import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClassDefs
import Hilbert16.CleanRoom.Calculus.OneRoomReads
import Hilbert16.CleanRoom.Calculus.PreparedRecorded
import Hilbert16.CleanRoom.Calculus.PreparedRouteEvaluatedSolves
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedSquareGraphSelection
import Hilbert16.CleanRoom.Calculus.SelectedBoundedPreparedReplies
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedList
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowComparisonNativeGraph
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Store
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The prepared solve on one marked graph of a regular square -/

set_option autoImplicit false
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

/-- Read the stored slots and each actual prepared evaluation on the
graph selected before those evaluations.
Source: `04-calculus.tex:210–241,663–694,927–1105`. -/
theorem solvesPreparedCuts_of_selectedSheetData
    {weight : ℝ}
    (select : ∀ d (Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u))
      (A : PacketRegimeWitness (Y 0).core) (context : S.context = (Y 0).core),
      CarriesEquations P Y → CarriesContext S Y →
      ∀ service : PreparedEvaluationService oldLater Y A,
        let V : ServedChart S.context := context.symm ▸ service.chart
        PreparedSquareSheetSelection V weight)
    (pull : ∀ d (Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u))
      (A : PacketRegimeWitness (Y 0).core) (context : S.context = (Y 0).core),
      ∀ (equations : CarriesEquations P Y) (carriesContext : CarriesContext S Y)
        (service : PreparedEvaluationService oldLater Y A),
        let H := (select d Y A context equations carriesContext service).sheets
        PreparedStoredOn newLater H.graph Y ∧
          ∀ s (fs : Fin s → PacketFormula (d + 1) (n + q) m k) (valid : ∀ i, Stage.wellFormed Y A (fs i)),
            let old := (service.evaluate s fs valid).evaluation.fields
            CarriesEquations P old → CarriesContext S old → PreparedRawLibrary newLater H.graph old) :
    SolvesPreparedCuts oldLater newLater S := by
  intro d Y A context equations carriesContext service
  let chosen := select d Y A context equations carriesContext service
  exact ⟨_, _, chosen.sheets.graph, chosen.comparison, pull d Y A context equations carriesContext service⟩

#print axioms nonempty_preparedSquareSheetSelection_of_selectedReplies
#print axioms solvesPreparedCuts_of_selectedSheetData

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
