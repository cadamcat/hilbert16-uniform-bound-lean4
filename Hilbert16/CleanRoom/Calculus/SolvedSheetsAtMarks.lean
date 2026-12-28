import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchScheme
import Hilbert16.CleanRoom.Calculus.ChartBarrier
import Hilbert16.CleanRoom.Calculus.ChartFrameServed
import Hilbert16.CleanRoom.Calculus.MarkReads
import Hilbert16.CleanRoom.Calculus.PreparedTrialMarks
import Hilbert16.CleanRoom.Calculus.RecordedGraph
import Hilbert16.CleanRoom.Calculus.SeedMarks
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SheetRules
import Hilbert16.CleanRoom.Calculus.SolvedMarkGerms
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The recorded sheet at a carried mark

The background evaluation provides a representative of the recorded
sheet. Its rule identifies the first mark and, by room rigidity,
the free path of a later mark.
Source: `04-calculus.tex:90–109,223–241,905–939,998–1004`.
-/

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
theorem SheetGraph.seed_markRule_of_background_SolvedSheetsAtMarks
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
theorem SheetGraph.seed_lifts_of_background_SolvedSheetsAtMarks
    (background : ∀ sign (j : Fin m), Z.background sign j j =
      (G.graph.atDepth sign j.castSucc).pullback G.graph.erase (S.context.background sign j j))
    {R : PacketRequest m n k b} {T : PacketTest F n b R} (E : PacketFlagEvaluation Z T)
    (rules : FollowsFreeRules T.path)
    (firstTag : ∀ sign, G.old T.path.freeLog sign S.context.firstBand = G.tag) :
    E.lift = pathMark G.old S.context.firstBand T.path.freeLog := by
  classical
  funext sign j
  obtain ⟨z, here, _⟩ := SheetGraph.exists_room_point T sign j (lt_add_one (T.geometry.room sign j).start)
  have rule := G.seed_markRule_of_background_SolvedSheetsAtMarks background E here
  have every (z : ℂ) (here : z ∈ (T.geometry.room sign j).domain) :=
    G.seed_markRule_of_background_SolvedSheetsAtMarks background E here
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
theorem SheetGraph.seed_lifts_of_served_background_SolvedSheetsAtMarks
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
  apply G.seed_lifts_of_background_SolvedSheetsAtMarks background (E i) (A.free_rules i)
  intro sign
  obtain ⟨inside, _⟩ := carried.references i ((A.test i).workingAnchor - R.backstep + 1) (by linarith)
  exact G.first_tag (room inside) _ sign

/-- At the recorded family marks the graph and all old functions have
the same germs, including on an ordinary recut of the solved chart. -/
theorem SheetGraph.sheetsAtMarks_of_background_SolvedSheetsAtMarks
    (V : ServedChart S.context) (V' : ServedChart Z)
    (background : ∀ sign (j : Fin m), Z.background sign j j =
      (G.graph.atDepth sign j.castSucc).pullback G.graph.erase (S.context.background sign j j))
    (marks : V'.mark = fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
    (room : V'.chart.realDomain ⊆ G.wideChartCore.realDomain) :
    SheetsAtMarks G.graph V V' := by
  intro R ι A _ carried E
  have lift := G.seed_lifts_of_served_background_SolvedSheetsAtMarks V' background marks room A carried E
  refine ⟨⟨[]⟩, CommonFar.nil, fun i sign j z _ _ => ?_⟩
  rw [lift i]
  exact ⟨fun r => ⟨r, EventuallyEq.rfl⟩, fun _ _ _ _ _ => SameGermAt.refl _ _ _⟩

/-- Both directions of the germ comparison for the member's seed are
paid on every carried family of the solved chart. -/
theorem SheetGraph.germs_of_background
    (V' : ServedChart Z) {K : PacketCore G.graph.Lift F n b}
    (sharedBackground : Z.background = K.background) (sharedLogarithm : Z.logarithm = K.logarithm)
    (background : ∀ sign (j : Fin m), Z.background sign j j =
      (G.graph.atDepth sign j.castSucc).pullback G.graph.erase (S.context.background sign j j))
    (marks : V'.mark = fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
    (room : V'.chart.realDomain ⊆ G.wideChartCore.realDomain)
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (carried : V'.carrier.Carries A) (E : ∀ i, PacketFlagEvaluation K (A.test i)) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain → H.Ready (A.test i).path z.re →
        SameGerms K sign j ((E i).lift sign j) (V'.mark (A.test i).path.freeLog sign j) ((A.test i).input z) ∧
        SameGerms K sign j (V'.mark (A.test i).path.freeLog sign j) ((E i).lift sign j) ((A.test i).input z) := by
  let seed (i : ι) := Seed.onFrame sharedBackground sharedLogarithm (E i) ((E i).lift true K.firstBand)
  exact germ_reads_of_marked_seeds V'.mark E
    (G.seed_lifts_of_served_background_SolvedSheetsAtMarks V' background marks room A carried seed)

#print axioms SheetGraph.seed_lifts_of_background_SolvedSheetsAtMarks
#print axioms SheetGraph.sheetsAtMarks_of_background_SolvedSheetsAtMarks
#print axioms SheetGraph.germs_of_background

end Hilbert16.CleanRoom
