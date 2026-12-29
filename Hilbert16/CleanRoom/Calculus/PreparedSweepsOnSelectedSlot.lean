import Hilbert16.CleanRoom.Calculus.PreparedSweepsOnFittedBox
import Hilbert16.CleanRoom.Calculus.PullbackCurveSweeps
/-! # The prepared old sweeps at the selected solved slot -/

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

end Hilbert16.CleanRoom.Series
