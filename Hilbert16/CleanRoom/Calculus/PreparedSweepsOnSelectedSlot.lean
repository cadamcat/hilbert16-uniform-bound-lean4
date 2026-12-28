import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.OneRoomReads
import Hilbert16.CleanRoom.Calculus.PreparedSweepsOnFittedBox
import Hilbert16.CleanRoom.Calculus.PullbackCurveSweeps
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomTrials
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedWideSlotColumns
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The prepared old sweeps at the selected solved slot -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {X : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  (G : SheetGraph X L weight)

def SlotSweeps {C' : PacketCore G.graph.Lift F n b} (V' : ServedChart C') (zone : Set (ComplexSpace n))
    (bound : ℕ) : Prop :=
  ∀ {U : Set (ComplexSpace (n + q))}, IsOpen U → Convex ℝ U → Blueprint.complexify (Fin.append b u) ∈ U →
      ∃ near : Set (ComplexSpace n), IsOpen near ∧ Blueprint.complexify b ∈ near ∧
        zone ∩ (L.complexDomain ∩ L.complexInput ⁻¹' U) ⊆ near ∧
      ∀ old : GoodSweeps V.chart, U ⊆ old.sweeps.near → old.sweeps.order ≤ bound →
        ∃ next : CurveSweeps V'.chart old.index, next.near = near ∧ next.order = max bound 2 ∧
          (∀ c y, next.value c y = old.sweeps.value c (realOrdinaryGraphInput y (G.wide.value y))) ∧
          next.owner = old.sweeps.owner ∧ next.offset = old.sweeps.offset ∧ next.period = old.sweeps.period

theorem slotSweeps_of_preimage {C' : PacketCore G.graph.Lift F n b} (V' : ServedChart C')
    (slot : G.RoomSlot G.wideSheetRoom V'.chart) {bound : ℕ} {zone : Set (ComplexSpace n)}
    (select : G.SweepsOnPreimage zone bound) : SlotSweeps G V' zone bound := by
  intro U opened convex centreIn
  obtain ⟨near, openNear, inNear, covers, read⟩ := select opened convex centreIn
  have sub : V'.chart.realDomain ⊆ G.wideChartCore.realDomain :=
    fun _ h => G.wideSheetRoom.wide (slot.room h)
  have background (y : Space (n + k)) (hy : y ∈ V'.chart.realDomain) :
      V'.chart.realBackgroundFunction y = G.wideChartCore.realBackgroundFunction y :=
    (slot.background y hy).trans (G.wideChartCore_roomSlot.background y (sub hy)).symm
  refine ⟨near, openNear, inNear, covers, fun old fits order => ?_⟩
  obtain ⟨sweeps, nearEq, jetEq, value, owner, offset, period⟩ := read old.sweeps fits order
  exact ⟨sweeps.onSubchart sub background sweeps.value (fun _ _ _ => rfl), nearEq, jetEq, value, owner, offset, period⟩

/-- At the actual solved slot, the selected old sweeps pull back over
one ordinary neighbourhood for the fixed order and earlier ambient.
Source: `03-separation.tex:91–112,149–172`; `04-calculus.tex:46–77,839–869,1077–1087`. -/
theorem solvedGoodSweeps_of_wideSlot_onPreimage (one : X.square.OneRoomReads)
    {C' : PacketCore G.graph.Lift F n b} (V' : ServedChart C')
    (slot : G.RoomSlot G.wideSheetRoom V'.chart) (bound : ℕ) :
    ∃ zone : Set (ComplexSpace n), IsOpen zone ∧ Blueprint.complexify b ∈ zone ∧
      ∀ {U : Set (ComplexSpace (n + q))}, IsOpen U → Convex ℝ U → Blueprint.complexify (Fin.append b u) ∈ U →
      ∃ near : Set (ComplexSpace n), IsOpen near ∧ Blueprint.complexify b ∈ near ∧
        zone ∩ (L.complexDomain ∩ L.complexInput ⁻¹' U) ⊆ near ∧
      ∀ old : GoodSweeps V.chart, U ⊆ old.sweeps.near → old.sweeps.order ≤ bound →
        ∃ next : CurveSweeps V'.chart old.index, next.near = near ∧ next.order = max bound 2 ∧
          (∀ c y, next.value c y = old.sweeps.value c (realOrdinaryGraphInput y (G.wide.value y))) ∧
          next.owner = old.sweeps.owner ∧ next.offset = old.sweeps.offset ∧ next.period = old.sweeps.period := by
  obtain ⟨zone, op, mem, select⟩ := G.wideChartCore_sweeps_onPreimage one S.contextData.regime bound
  exact ⟨zone, op, mem, slotSweeps_of_preimage G V' slot select⟩

theorem solvedGoodSweeps_of_wideSlot_onPreparedNear (one : X.square.OneRoomReads)
    {C' : PacketCore G.graph.Lift F n b} (V' : ServedChart C')
    (slot : G.RoomSlot G.wideSheetRoom V'.chart) (bound : ℕ)
    {U : Set (ComplexSpace (n + q))} (opened : IsOpen U) (convex : Convex ℝ U)
    (germ : Blueprint.complexify (Fin.append b u) ∈ U) :
    ∃ near : Set (ComplexSpace n), IsOpen near ∧ Blueprint.complexify b ∈ near ∧
      ∀ old : GoodSweeps V.chart, U ⊆ old.sweeps.near → old.sweeps.order ≤ bound →
        ∃ next : CurveSweeps V'.chart old.index, next.near = near ∧ next.order = max bound 2 ∧
          (∀ c y, next.value c y = old.sweeps.value c (realOrdinaryGraphInput y (G.wide.value y))) ∧
          next.owner = old.sweeps.owner ∧ next.offset = old.sweeps.offset ∧ next.period = old.sweeps.period := by
  obtain ⟨_, _, _, read⟩ := solvedGoodSweeps_of_wideSlot_onPreimage G one V' slot bound
  obtain ⟨near, op, mem, _, pay⟩ := read opened convex germ
  exact ⟨near, op, mem, pay⟩

#print axioms solvedGoodSweeps_of_wideSlot_onPreimage
#print axioms solvedGoodSweeps_of_wideSlot_onPreparedNear

end Hilbert16.CleanRoom.Series
