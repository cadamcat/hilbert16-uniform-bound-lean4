import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ChartBarrier
import Hilbert16.CleanRoom.Calculus.LabelPull
import Hilbert16.CleanRoom.Calculus.RecordedGraph
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.RootCore
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SeriesLabelGerms
import Hilbert16.CleanRoom.Calculus.SeriesLabels
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SheetRules
import Hilbert16.CleanRoom.Calculus.SolvedMarkGerms
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The recorded first-sheet mark and the central raw

Every recorded first sheet has the one real determination of the
chart. The central raw therefore has the same germ at the erased marks
of two represented first sheets. At later depths the root normalization
leaves the old raw functions used by the label rules.
Source: `04-calculus.tex:90–109,223–241,675–687,905–939,998–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.Stage

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ} (H : SheetGraph X L weight)

/-- Every representative of the recorded first sheet has the fixed real mark. -/
theorem SheetGraph.first_representative_mark {sign : Bool} {j : Fin m} (first : j.val = 0)
    {t : H.graph.Lift} {x : ComplexSpace (n + k)}
    (r : VectorRepresentativeAt (H.graph.atDepth sign j.castSucc) t x) :
    t = (H.tag, none) := by
  have root : j = S.context.firstBand := Fin.ext (first.trans S.context.firstBand_zero.symm)
  obtain ⟨sheet, recorded, _⟩ := recordedGraph_selected r
  have noPath := recorded.first root
  have rule := (recorded.kept x sheet.contains).1
  change MarkRule S H.old H.tag sign j t x at rule
  have tag : t.1 = H.tag := by
    unfold MarkRule at rule
    rw [noPath] at rule
    exact rule.2
  exact Prod.ext tag noPath

namespace Series

variable {C' : PacketCore H.graph.Lift F n b} {V : ServedChart S.context} {V' : ServedChart C'}

/-- The sheet comparison pays the normalized scalar's mark reads, using
the old list's reads of the original scalar. -/
theorem rootSeries_readsAtMarks (sheets : SheetsAtMarks H.graph V V')
    (context : ReadsAtMarks V.carrier V.mark S.context) (equations : ∀ r, ReadsAtMarks V.carrier V.mark (P.equation r))
    (symbols : FunctionsReadAtMarks V.carrier V.mark (symbolRaws S))
    (D : PullRoom H.graph) {Key : Type} (path : H.graph.Lift → Key)
    (C : PacketCore Tag F (n + q) (Fin.append b u)) (clean : Bool) (positive : clean = true → C.tree.array.IsPositive)
    (inside : ∀ y ∈ D.realDomain, realOrdinaryGraphInput y (D.value y) ∈ C.realDomain)
    (marks : ∀ y ∈ D.realDomain, C.realLift (realOrdinaryGraphInput y (D.value y)) = H.graph.erase (D.realLift y))
    (read : ReadsAtMarks V.carrier V.mark C) :
    ReadsAtMarks V'.carrier V'.mark (seriesCore H.graph D path (rootCore C) clean positive inside marks) := by
  intro Q ι A angular carried seed
  obtain ⟨far, common, same⟩ := sheets A angular carried seed
  refine ⟨far, common, fun i sign j z room ready => ?_⟩
  obtain ⟨graph, old⟩ := same i sign j z room ready
  refine labelCore_sameGerms H.graph D path (rootCore C) (scalarLabels H.graph (rootCore C).toPacketAtlas clean positive)
    (backgroundLabels H.graph (rootCore C))
    (fun sign j l => seriesLabels_zero _ _ H.graph (C.background_positive l) sign j)
    (fun l => solvedArray_positive _ _ H.graph.ordinary (C.background_positive l))
    (fun l sign j a h => seriesChildren_nonneg _ _ H.graph.ordinary (C.background_positive l) sign j a h)
    inside marks graph fun r => ?_
  let t := (seed i).lift sign j
  let t' := V'.mark (A.test i).path.freeLog sign j
  let x := ordinaryGraphInput ((A.test i).input z) ((H.graph.atDepth sign j.castSucc).value r.representative ((A.test i).input z))
  have base : SameGerms C sign j (H.graph.erase t) (H.graph.erase t') x :=
    sameGerms_of_bands fun a => old _ _ (readsAtMarks_bands read) r a
  have core : SameGerms (rootCore C) sign j (H.graph.erase t) (H.graph.erase t') x := by
    refine ⟨fun α ha => ?_, base.backgroundRaw, base.background, base.logarithm⟩
    by_cases first : j.val = 0
    · obtain ⟨r', _⟩ := graph r
      have lifts : t = t' := (H.first_representative_mark first r).trans (H.first_representative_mark first r').symm
      rw [lifts]
      exact fun r₀ => ⟨r₀, Filter.EventuallyEq.rfl⟩
    · rw [rootCore_raw_of_ne C sign (fun zero => first (ha.symm.trans (congrArg Fin.val zero)))]
      exact base.raw α ha
  obtain ⟨raws, backgrounds⟩ := scalarLabels_readAt H.graph (rootCore C) clean positive sign j _ _ _
    (sameGerms_of_bands fun a => old _ _ (readsAtMarks_bands context) r a)
    (fun c => sameGerms_of_bands fun a => old _ _ (readsAtMarks_bands (equations c)) r a)
    (fun s => old _ _ symbols r s) core
  exact ⟨raws, backgrounds, core⟩

#print axioms SheetGraph.first_representative_mark
#print axioms rootSeries_readsAtMarks

end Series

end Hilbert16.CleanRoom
