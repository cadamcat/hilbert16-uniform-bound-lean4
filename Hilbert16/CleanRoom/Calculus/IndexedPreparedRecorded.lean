import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.IndexedCutDatumInputs
import Hilbert16.CleanRoom.Calculus.IndexedCutGeometry
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PreparedRecorded
import Hilbert16.CleanRoom.Calculus.PreparedShortWindows
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedList
import Hilbert16.CleanRoom.Calculus.SolvedListOfMembers
import Hilbert16.CleanRoom.Calculus.SolvedMemberReads
import Hilbert16.CleanRoom.Calculus.SolvedMembersOfGraph
import Hilbert16.CleanRoom.Calculus.SolvedRegime
import Hilbert16.CleanRoom.Calculus.SolvedRestricted
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.Calculus.SolvedSlotCharts
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
/-! # The prepared record of the central atoms of an indexed cut -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {wide : WideChart S.context} {square : WideSquare S wide} {limit : OrdinaryImplicitLimit P} {weight : ℝ}
  [NeZero v] {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}

open Set
open Hilbert16.CleanRoom.JointGrowth (ReadsAtMarks)
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft

/-- The selected graph's wide service is also the service of the unlisted
first solved core of the indexed cut.
Source: `04-calculus.tex:90–127,223–241,623–652,905–1004`. -/
def frameCutHeadServedChart_of_occurrences (H : SheetGraph square limit weight)
    (cut : PacketRestriction S.context (raw 0).core)
    (frame : ∀ e, FrameOf (raw 0).core (raw e).core)
    (contains : ∀ e, (raw 0).core.realDomain ⊆ (raw e).core.realDomain)
    (clean : Fin v → Bool) (positive : ∀ e, clean e = true → (raw e).core.tree.array.IsPositive)
    (tag : H.graph.Lift) (direction : Fin (n + k)) (lists : Fin v → ItemDomainLists m n b)
    (served : ServedChart H.wideChartCore) :
    ServedChart ((frameCutMembers_of_occurrences H cut frame contains clean positive tag direction).core 0) := by
  let members := (frameCutMembers_of_occurrences H cut frame contains clean positive tag direction).withOperandRoot true
  let first := members.sameFrame lists Subset.rfl
  let central := frameCutServedChartOfWide_of_occurrences H cut frame contains clean positive tag direction lists served
  exact ServedChart.ofFrame central first.background first.logarithm Subset.rfl
    (fun x _ => congrFun first.realLift x)

#print axioms frameCutHeadServedChart_of_occurrences

/-- The selected fitted answers on the unlisted head give a prepared
record on the central atoms of their original indexed cut.
Source: `03-separation.tex:91–112,142–172`;
`04-calculus.tex:42–77,223–241,905–953`. -/
theorem frameCutNativePreparedRecorded_of_occurrences (H : SheetGraph square limit weight)
    (cut : PacketRestriction S.context (raw 0).core)
    (frame : ∀ e, FrameOf (raw 0).core (raw e).core)
    (contains : ∀ e, (raw 0).core.realDomain ⊆ (raw e).core.realDomain)
    (oldChart : ServedChart S.context)
    (readOld : ∀ e, ReadsAtMarks (oldChart.restrict cut).carrier oldChart.mark (raw e).core)
    (equations : CarriesEquations P raw) (context : CarriesContext S raw)
    (clean : Fin v → Bool) (positive : ∀ e, clean e = true → (raw e).core.tree.array.IsPositive)
    (tag : H.graph.Lift) (direction : Fin (n + k)) (lists : Fin v → ItemDomainLists m n b)
    (served : ServedChart H.wideChartCore) (chart : served.chart = H.wideChartCore)
    (marks : served.mark = fun φ sign j => pathMark H.old S.context.firstBand φ sign j)
    {solvedNear : ℕ → Set (ComplexSpace n)} {coherence : ℕ}
    (service : PreparedRoomServices
      (frameCutHeadServedChart_of_occurrences H cut frame contains clean positive tag direction
        (fun _ => ItemDomainLists.empty) served) solvedNear)
    {growth : Fin v → PacketRequest m n k b → ℝ}
    (shape : ∀ e Q R, Q.SameGrowthShape R → growth e Q = growth e R)
    (answers : let members := (frameCutMembers_of_occurrences H cut frame contains clean positive tag direction).withOperandRoot true
      PreparedListAnswers
        (frameCutHeadServedChart_of_occurrences H cut frame contains clean positive tag direction
          (fun _ => ItemDomainLists.empty) served)
        (members.atom lists) growth)
    (short : answers.ShortWindows)
    (datums : let members := (frameCutMembers_of_occurrences H cut frame contains clean positive tag direction).withOperandRoot true
      let first := members.sameFrame lists Subset.rfl
      PreparedMemberDatumPlans (preparedListAnswers_sameFrame first answers) 0) :
    let members := (frameCutMembers_of_occurrences H cut frame contains clean positive tag direction).withOperandRoot true
    PreparedRecorded (members.atom lists 0).core (fun e => (members.atom lists e).core) := by
  let members := (frameCutMembers_of_occurrences H cut frame contains clean positive tag direction).withOperandRoot true
  let first := members.sameFrame lists Subset.rfl
  let atoms := fun e => first.atom (members.atom lists e)
  let slot := frameCutServedChartOfWide_of_occurrences H cut frame contains clean positive tag direction lists served
  let selected := preparedListAnswers_sameFrame first answers
  have shortSelected := preparedListAnswers_sameFrame_shortWindows first short
  obtain ⟨reads, marksAt, backgrounds, coherent⟩ :=
    frameCutNativeDatumGeometry_of_occurrences H cut frame contains oldChart readOld equations context
      clean positive tag direction lists served chart marks coherence
  obtain ⟨_, _, regime, _⟩ := regimeAt_erased S.contextData.regime (atoms 0).core
    ((frameCutRoom_spec H cut).2.2.2.2.2 S.contextData.regime)
  have finite : PreparedFiniteListLaw slot solvedNear coherence atoms :=
    ⟨service, backgrounds 0, marksAt, ⟨reads 0, reads⟩, coherent, ⟨growth, shape, selected, shortSelected⟩,
      fun _ => Subset.rfl, members.pruned lists⟩
  have law : PreparedListedLaw (atoms 0).core atoms :=
    ⟨slot, solvedNear, coherence, finite, ⟨regime⟩, 0, rfl⟩
  exact PreparedRecorded.of_law (fun _ => Subset.rfl) law
    (selected.jointLaw_of_memberDatumPlans shape 0 datums)

#print axioms frameCutNativePreparedRecorded_of_occurrences

end Hilbert16.CleanRoom.Series
