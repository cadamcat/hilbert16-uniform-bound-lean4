import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.OneRoomReads
import Hilbert16.CleanRoom.Calculus.PullbackCurveSweeps
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomTrials
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedColumnCurves
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The wide sweeps at a restricted solved slot

The selected solved slot has the wide real backgrounds throughout
its real room. The wide branch gives the same sweeps there, with the
original lattices and owning bands.
Source: `03-separation.tex:91–112,149–172`;
`04-calculus.tex:101–127,663–694,1077–1087`.
-/
set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {X : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  (G : SheetGraph X L weight)
  {Co : PacketCore Tag F (n + q) (Fin.append b u)} {cut : PacketRestriction S.context Co}
  {old : Fin v → FrameAtom Co} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}

/-- Read the wide sweeps on the actual restricted chart. The global
formula for the sweeps uses the wide branch and their estimates are
only required on the real room of that chart. -/
theorem solvedColumns_of_wideSlot (one : X.square.OneRoomReads)
    (law : ListAnswers (V.restrict cut) old g) {C' : PacketCore G.graph.Lift F n b} (V' : ServedChart C')
    (slot : G.RoomSlot G.wideSheetRoom V'.chart) : SolvedColumns law V' G.wide.value := by
  intro a
  obtain ⟨sweeps, value, owner, offset, period⟩ :=
    G.wideChartCore_sweeps one S.contextData.regime (law.good a).sweeps (fun _ _ => rfl)
  have sub : V'.chart.realDomain ⊆ G.wideChartCore.realDomain :=
    fun _ h => G.wideSheetRoom.wide (slot.room h)
  have background (y : Space (n + k)) (hy : y ∈ V'.chart.realDomain) :
      V'.chart.realBackgroundFunction y = G.wideChartCore.realBackgroundFunction y :=
    (slot.background y hy).trans (G.wideChartCore_roomSlot.background y (sub hy)).symm
  exact ⟨sweeps.onSubchart sub background sweeps.value (fun _ _ _ => rfl), value, owner, offset, period⟩

/-- The selected sweeps over a fixed old request class have a common
order on the solved chart before its ordinary room is fixed. Their values and lattices
are those of the particular selected old answer.
Source: `03-separation.tex:91–112,149–172`; `04-calculus.tex:101–127,1077–1087`.
-/
theorem solvedGoodSweeps_of_wideSlot_beforeRoom (one : X.square.OneRoomReads)
    {C' : PacketCore G.graph.Lift F n b} (V' : ServedChart C')
    (slot : G.RoomSlot G.wideSheetRoom V'.chart)
    (bound : ℕ) :
    ∃ jets : ℕ, ∀ {U : Set (ComplexSpace (n + q))}, IsOpen U → Blueprint.complexify (Fin.append b u) ∈ U →
      ∃ near : Set (ComplexSpace n), IsOpen near ∧ Blueprint.complexify b ∈ near ∧
      ∀ oldGood : GoodSweeps V.chart, U ⊆ oldGood.sweeps.near → oldGood.sweeps.order ≤ bound →
        ∃ T : CurveSweeps V'.chart oldGood.index, T.near = near ∧ T.order = jets ∧
          (∀ c y, T.value c y = oldGood.sweeps.value c (realOrdinaryGraphInput y (G.wide.value y))) ∧
          T.owner = oldGood.sweeps.owner ∧ T.offset = oldGood.sweeps.offset ∧ T.period = oldGood.sweeps.period := by
  obtain ⟨jets, prepare⟩ := G.wideChartCore_sweeps_beforeRoom one S.contextData.regime bound
    (branch := G.wide.value) (fun _ _ => rfl)
  refine ⟨jets, fun {U} opened germ => ?_⟩
  obtain ⟨near, openNear, inNear, read⟩ := prepare opened germ
  have sub : V'.chart.realDomain ⊆ G.wideChartCore.realDomain :=
    fun _ h => G.wideSheetRoom.wide (slot.room h)
  have background (y : Space (n + k)) (hy : y ∈ V'.chart.realDomain) :
      V'.chart.realBackgroundFunction y = G.wideChartCore.realBackgroundFunction y :=
    (slot.background y hy).trans (G.wideChartCore_roomSlot.background y (sub hy)).symm
  refine ⟨near, openNear, inNear, fun oldGood fits order => ?_⟩
  obtain ⟨sweeps, nearEq, jetEq, value, owner, offset, period⟩ := read oldGood.sweeps fits order
  exact ⟨sweeps.onSubchart sub background sweeps.value (fun _ _ _ => rfl), nearEq, jetEq, value, owner, offset, period⟩

/-- The selected sweeps over a fixed old request class have a common
ordinary room and order on the solved chart. Their values and lattices
are those of the particular selected old answer.
Source: `03-separation.tex:91–112,149–172`; `04-calculus.tex:101–127,1077–1087`.
-/
theorem solvedGoodSweeps_of_wideSlot_in (one : X.square.OneRoomReads)
    {C' : PacketCore G.graph.Lift F n b} (V' : ServedChart C')
    (slot : G.RoomSlot G.wideSheetRoom V'.chart)
    {U : Set (ComplexSpace (n + q))} (opened : IsOpen U) (germ : Blueprint.complexify (Fin.append b u) ∈ U)
    (bound : ℕ) :
    ∃ (near : Set (ComplexSpace n)) (jets : ℕ), IsOpen near ∧ Blueprint.complexify b ∈ near ∧
      ∀ oldGood : GoodSweeps V.chart, U ⊆ oldGood.sweeps.near → oldGood.sweeps.order ≤ bound →
        ∃ T : CurveSweeps V'.chart oldGood.index, T.near = near ∧ T.order = jets ∧
          (∀ c y, T.value c y = oldGood.sweeps.value c (realOrdinaryGraphInput y (G.wide.value y))) ∧
          T.owner = oldGood.sweeps.owner ∧ T.offset = oldGood.sweeps.offset ∧ T.period = oldGood.sweeps.period := by
  obtain ⟨jets, prepare⟩ := solvedGoodSweeps_of_wideSlot_beforeRoom G one V' slot bound
  obtain ⟨near, openNear, inNear, read⟩ := prepare opened germ
  exact ⟨near, jets, openNear, inNear, read⟩

/-- The selected sweeps over a fixed old request class have a common
ordinary room and order on the solved chart. Their values and lattices
are those of the particular selected old answer.
Source: `03-separation.tex:91–112,149–172`; `04-calculus.tex:101–127,1077–1087`.
-/
theorem solvedSweeps_of_wideSlot_in (one : X.square.OneRoomReads)
    (law : ListAnswers (V.restrict cut) old g) {C' : PacketCore G.graph.Lift F n b} (V' : ServedChart C')
    (slot : G.RoomSlot G.wideSheetRoom V'.chart)
    {U : Set (ComplexSpace (n + q))} (opened : IsOpen U) (germ : Blueprint.complexify (Fin.append b u) ∈ U)
    (bound : ℕ) :
    ∃ (near : Set (ComplexSpace n)) (jets : ℕ), IsOpen near ∧ Blueprint.complexify b ∈ near ∧
      ∀ a : law.Answer, U ⊆ (law.good a).sweeps.near → (law.good a).sweeps.order ≤ bound →
        ∃ T : CurveSweeps V'.chart (law.good a).index, T.near = near ∧ T.order = jets ∧
          (∀ c y, T.value c y = (law.good a).sweeps.value c (realOrdinaryGraphInput y (G.wide.value y))) ∧
          T.owner = (law.good a).sweeps.owner ∧ T.offset = (law.good a).sweeps.offset ∧ T.period = (law.good a).sweeps.period := by
  obtain ⟨near, jets, openNear, inNear, read⟩ := solvedGoodSweeps_of_wideSlot_in G one V' slot opened germ bound
  exact ⟨near, jets, openNear, inNear, fun a => read (law.good a)⟩

#print axioms solvedGoodSweeps_of_wideSlot_beforeRoom
#print axioms solvedGoodSweeps_of_wideSlot_in
#print axioms solvedSweeps_of_wideSlot_in
#print axioms solvedColumns_of_wideSlot

end Hilbert16.CleanRoom.Series
