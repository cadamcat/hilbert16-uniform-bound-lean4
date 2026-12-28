import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchScheme
import Hilbert16.CleanRoom.Calculus.ChartBarrier
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.GraphProductRoom
import Hilbert16.CleanRoom.Calculus.MarkReads
import Hilbert16.CleanRoom.Calculus.RecordedGraph
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.SeedMarks
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SheetRules
import Hilbert16.CleanRoom.Calculus.SolvedMarkGerms
import Hilbert16.CleanRoom.Calculus.SolvedRestricted
import Hilbert16.CleanRoom.Calculus.SolvedSlotCharts
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The recorded sheets at the first slot of a fitted cut -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ} (G : SheetGraph X L weight)
  {Z : PacketCore G.graph.Lift F n b}

/-- A seed of a frame with pulled backgrounds obeys the rule of the
recorded graph at every room point. -/
theorem SheetGraph.seed_markRule_of_background
    (background : ∀ sign (j : Fin m), Z.background sign j j =
      (G.graph.atDepth sign j.castSucc).pullback G.graph.erase (S.context.background sign j j))
    {R : PacketRequest m n k b} {T : PacketTest F n b R} (E : PacketFlagEvaluation Z T)
    {sign : Bool} {j : Fin m} {z : ℂ} (here : z ∈ (T.geometry.room sign j).domain) :
    MarkRule S G.old G.tag sign j (E.lift sign j) (T.input z) := by
  obtain ⟨r⟩ := (E.frameAt here j).1
  rw [background sign j] at r
  let rep : VectorRepresentativeAt (G.graph.atDepth sign j.castSucc) (E.lift sign j) (T.input z) :=
    ⟨r.representative.graph, r.contains.1, r.same_lift⟩
  obtain ⟨sheet, recorded, _⟩ := recordedGraph_selected (unique := G.scheme.unique) (R := G.actual)
    (B := G.branch) (L := L) (products := G.products) (real := G.real) rep
  exact (recorded.kept _ sheet.contains).1

/-- On a carried family with pulled backgrounds, the mark of each
evaluation is the recorded mark of its own path. -/
theorem SheetGraph.seed_lifts_of_background
    (background : ∀ sign (j : Fin m), Z.background sign j j =
      (G.graph.atDepth sign j.castSucc).pullback G.graph.erase (S.context.background sign j j))
    {R : PacketRequest m n k b} {T : PacketTest F n b R} (E : PacketFlagEvaluation Z T)
    (rules : FollowsFreeRules T.path)
    (firstTag : ∀ sign, G.old T.path.freeLog sign S.context.firstBand = G.tag) :
    E.lift = pathMark G.old S.context.firstBand T.path.freeLog := by
  classical
  funext sign j
  obtain ⟨z, here, _⟩ := SheetGraph.exists_room_point T sign j (lt_add_one (T.geometry.room sign j).start)
  have rule := G.seed_markRule_of_background background E here
  have every (z : ℂ) (here : z ∈ (T.geometry.room sign j).domain) :=
    G.seed_markRule_of_background background E here
  revert rule every
  generalize E.lift sign j = t
  rcases t with ⟨old, _ | ψ⟩
  · intro rule _
    obtain ⟨first, equal⟩ := rule
    subst j
    change old = G.tag at equal
    change ((old, none) : PathLift Tag k) = (G.old T.path.freeLog sign S.context.firstBand,
      if S.context.firstBand = S.context.firstBand then none else some T.path.freeLog)
    rw [equal, firstTag sign, if_pos rfl]
  · intro rule every
    obtain ⟨later, mark, ⟨Q, hQ, tuned⟩, _⟩ := rule
    subst ψ
    have near : ∀ᶠ u in atTop, ∀ z ∈ (T.geometry.room sign j).domain, z.re = u → ∃ z' : ℂ,
        |z'.im| < Real.pi ∧ |(Complex.exp z').im| < Real.pi ∧
        ∀ l, ‖Complex.exp (T.path.freeLog z l) - Complex.exp (Q.freeLog z' l)‖ <
          ‖Complex.exp (Q.freeLog z' l)‖ * Real.exp (-Real.exp (Real.exp (pathSize Q.freeLog z'))) :=
      Eventually.of_forall fun _ z here _ => by
        obtain ⟨_, _, _, time, low, inner, close⟩ := every z here
        exact ⟨time, low, inner, fun l => by simpa only [PacketTest.input, Fin.append_right] using close l⟩
    have equal := roomRigidity T.geometry rules tuned.follows sign j near
    change ((old, some Q.freeLog) : PathLift Tag k) = (G.old T.path.freeLog sign j,
      if j = S.context.firstBand then none else some T.path.freeLog)
    rw [if_neg later]
    refine Prod.ext ?_ (by rw [equal])
    change old = _
    rw [← equal]
    exact mark

/-- All flags on a carried family with this pulled frame are at the
marks of the served chart. -/
theorem SheetGraph.seed_lifts_of_served_background
    (V' : ServedChart Z)
    (background : ∀ sign (j : Fin m), Z.background sign j j =
      (G.graph.atDepth sign j.castSucc).pullback G.graph.erase (S.context.background sign j j))
    (marks : V'.mark = fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
    (room : V'.chart.realDomain ⊆ G.wideChartCore.realDomain)
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (carried : V'.carrier.Carries A) (E : ∀ i, PacketFlagEvaluation Z (A.test i)) :
    ∀ i, (E i).lift = V'.mark (A.test i).path.freeLog := by
  intro i
  rw [marks]
  apply G.seed_lifts_of_background background (E i) (A.free_rules i)
  intro sign
  obtain ⟨inside, _⟩ := carried.references i ((A.test i).workingAnchor - R.backstep + 1) (by linarith)
  exact G.first_tag (room inside) _ sign

/-- At the recorded family marks the graph and all old functions have
the same germs, including on an ordinary recut of the solved chart. -/
theorem SheetGraph.sheetsAtMarks_of_background
    (V : ServedChart S.context) (V' : ServedChart Z)
    (background : ∀ sign (j : Fin m), Z.background sign j j =
      (G.graph.atDepth sign j.castSucc).pullback G.graph.erase (S.context.background sign j j))
    (marks : V'.mark = fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
    (room : V'.chart.realDomain ⊆ G.wideChartCore.realDomain) :
    SheetsAtMarks G.graph V V' := by
  intro R ι A _ carried E
  have lift := G.seed_lifts_of_served_background V' background marks room A carried E
  refine ⟨⟨[]⟩, CommonFar.nil, fun i sign j z _ _ => ?_⟩
  rw [lift i]
  exact ⟨fun r => ⟨r, EventuallyEq.rfl⟩, fun _ _ _ _ _ => SameGermAt.refl _ _ _⟩

#print axioms SheetGraph.sheetsAtMarks_of_background

end Hilbert16.CleanRoom

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination JointGrowth

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {X : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  (H : SheetGraph X L weight) [NeZero v]
  {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
  {near₀ : Set (ComplexSpace (n + q))} {order₀ : ℕ}
  (cut : PacketRestriction S.context (raw 0).core)
  (listed : ListedOn (V.restrict cut) near₀ order₀ fun e => (raw e).core)
  (clean : Fin v → Bool) (positive : ∀ e, clean e = true → (raw e).core.tree.array.IsPositive)

/-- The wide served frame of the selected graph is a served frame of
the restricted first slot, with the same path marks.
Source: `04-calculus.tex:90–127,223–241,623–652,905–1004`. -/
def frameCutServedChartOfWide (wide : ServedChart H.wideChartCore) :
    ServedChart (frameCutSlot H cut listed clean positive 0) := by
  let Z := frameCutSlot H cut listed clean positive 0
  have background : Z.background = H.wideChartCore.background := by
    funext sign j l
    change (H.graph.atDepth sign j.castSucc).pullback H.graph.erase ((raw 0).core.background sign j l) =
      (H.graph.atDepth sign j.castSucc).pullback H.graph.erase (V.chart.background sign j l)
    rw [cut.background, V.background]
  have logarithm : Z.logarithm = H.wideChartCore.logarithm := by
    funext sign j l
    change (H.graph.atDepth sign j.castSucc).pullback H.graph.erase ((raw 0).core.logarithm sign j l) =
      (H.graph.atDepth sign j.castSucc).pullback H.graph.erase (V.chart.logarithm sign j l)
    rw [cut.logarithm, V.logarithm]
  have insideGraph : Z.realDomain ⊆ H.graph.realDomain := (frameCutRoom_spec H cut).1
  have insideWide : Z.realDomain ⊆ H.wideChartCore.realDomain := by
    intro y hy
    have here := insideGraph hy
    change packetOrdinaryInput y ∈ H.products.ordinary ∧ packetFreeInput y ∈ H.products.free at here
    rw [H.ordinary, H.free] at here
    exact ⟨here.1.1, here.2.2⟩
  have lift (y : Space (n + k)) (hy : y ∈ Z.realDomain) : Z.realLift y = H.wideChartCore.realLift y := by
    have here := insideGraph hy
    have source := H.graph.source_room y here.1 here.2
    change (frameCutRoom H cut).realLift y = (H.tag, none)
    rw [(frameCutRoom_spec H cut).2.2.1]
    change (S.context.realLift (realOrdinaryGraphInput y (H.branch.value y)), none) = (H.tag, none)
    rw [H.tagged y source]
  exact ServedChart.ofFrame wide background logarithm insideWide lift

/-- The restricted slot on that frame reads the recorded sheet germs
at its chart's path marks. Source: `04-calculus.tex:90–109,905–939`. -/
theorem frameCutServedChartOfWide_sheetsAtMarks (wide : ServedChart H.wideChartCore)
    (chart : wide.chart = H.wideChartCore)
    (marks : wide.mark = fun φ sign j => pathMark H.old S.context.firstBand φ sign j) :
    SheetsAtMarks H.graph V (frameCutServedChartOfWide H cut listed clean positive wide) := by
  refine H.sheetsAtMarks_of_background V (frameCutServedChartOfWide H cut listed clean positive wide)
    (fun sign j => ?_) marks ?_
  · change (H.graph.atDepth sign j.castSucc).pullback H.graph.erase ((raw 0).core.background sign j j) = _
    rw [cut.background]
  · change wide.chart.realDomain ⊆ H.wideChartCore.realDomain
    rw [chart]

/-- At the actual first slot the recorded sheet germs give the
member reads at the marked chart. -/
theorem frameCutServedChartOfWide_readsAtMarks (wide : ServedChart H.wideChartCore)
    (chart : wide.chart = H.wideChartCore)
    (marks : wide.mark = fun φ sign j => pathMark H.old S.context.firstBand φ sign j) :
    SolvedReadsAtMarks H.graph V (frameCutServedChartOfWide H cut listed clean positive wide) :=
  SolvedReadsAtMarks.of_sheets (frameCutServedChartOfWide_sheetsAtMarks H cut listed clean positive wide chart marks)

#print axioms frameCutServedChartOfWide
#print axioms frameCutServedChartOfWide_sheetsAtMarks
#print axioms frameCutServedChartOfWide_readsAtMarks

end Hilbert16.CleanRoom.Series
