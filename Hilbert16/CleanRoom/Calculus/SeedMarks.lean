import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.AngularControlsDomainRestriction
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BandSegments
import Hilbert16.CleanRoom.Calculus.BranchScheme
import Hilbert16.CleanRoom.Calculus.ChartBarrier
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.MarkReads
import Hilbert16.CleanRoom.Calculus.RecordedGraph
import Hilbert16.CleanRoom.Calculus.RoomPathEqual
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SheetRules
import Hilbert16.CleanRoom.Calculus.SolvedSlotCore
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The lifts of an evaluation of a solved scalar are the marks of its free path

An evaluation of a solved scalar on a test has in every band one lift, at which the sheets of the graph are defined on
the whole room of the band. A sheet of a later band is recorded along a free path whose inputs lie extremely near to
the inputs of the graph. So on the whole room of the band the inputs of the test lie extremely near to that path, and a
free path with this property is the free path of the test. The lift of the evaluation is then the mark of the free
path of the test, and every scalar has the same germs at both.
Source: `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:95–109,223–241,927–939,998–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- **Whole-room rigidity of free paths.** A free path whose inputs at the points of the room of one band of another
path, far out, lie extremely near to its own inputs at some time below the first period is that path.
Source: `02-flags.tex:288–336,581–697`; `04-calculus.tex:223–241,927–939,998–1004`. -/
def RoomRigidity : Prop :=
  ∀ {m k : ℕ} {F : FlagSignature m k} {P Q : FreePath F} (G : AngularGeometry P), FollowsFreeRules P →
    FollowsFreeRules Q → ∀ (sign : Bool) (j : Fin m),
      (∀ᶠ u in atTop, ∀ z ∈ (G.room sign j).domain, z.re = u → ∃ z' : ℂ, |z'.im| < Real.pi ∧
        |(Complex.exp z').im| < Real.pi ∧ ∀ l, ‖Complex.exp (P.freeLog z l) - Complex.exp (Q.freeLog z' l)‖ <
          ‖Complex.exp (Q.freeLog z' l)‖ * Real.exp (-Real.exp (Real.exp (pathSize Q.freeLog z')))) →
      Q.freeLog = P.freeLog

/-- **Whole-room rigidity of free paths holds**: the room of a band has a segment of band points at every far real
time, along which the difference of the two paths at each node is carried to the real time.
Source: `02-flags.tex:288–336,581–697`; `04-calculus.tex:223–241,927–939,998–1004`. -/
theorem roomRigidity : RoomRigidity := by
  intro m k F P Q G rulesP rulesQ sign j near
  obtain ⟨κ, κ0, κ1, segments⟩ := G.band_segments sign j near
  exact freeLog_eq_of_segments rulesP rulesQ
    (fun i i' h => G.gap_diverges _ _ (F.freeNode.lt_iff_lt.mpr h)) κ0 κ1 segments

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- A room of a test has a point at every real part past its start. -/
theorem exists_room_point {R₁ : PacketRequest m n k b} (T : PacketTest F n b R₁) (sign : Bool) (j : Fin m) {u₀ : ℝ}
    (late : (T.geometry.room sign j).start < u₀) : ∃ z : ℂ, z ∈ (T.geometry.room sign j).domain ∧ z.re = u₀ := by
  have ord := (T.geometry.room sign j).ordered u₀ late
  have cp := (T.geometry.room sign j).collar_positive u₀ late
  have sp := (T.geometry.room sign j).side_positive u₀ late
  have unit : lateralSign sign * lateralSign sign = 1 := by cases sign <;> simp [lateralSign]
  set v := (T.geometry.room sign j).good u₀
  have hre : (atHeight sign u₀ v).re = u₀ := by simp [atHeight]
  have him : (atHeight sign u₀ v).im = lateralSign sign * v := by simp [atHeight]
  have hh : signedHeight sign (atHeight sign u₀ v) = v := by
    rw [signedHeight, him, ← mul_assoc, unit, one_mul]
  refine ⟨atHeight sign u₀ v, ⟨?_, ?_, ?_⟩, hre⟩
  · rw [hre]
    exact late
  · rw [hre, hh]
    linarith [ord.1]
  · rw [hre, hh]
    linarith [ord.2.1, ord.2.2]

/-- At every point of a room, the lift of an evaluation of a solved slot follows the rule of the marks of the graph at
the input of the test. -/
theorem seed_markRule {Q : RealPacketField Tag F (n + q) (Fin.append b u)} {restrict : PacketRestriction S.context Q.core}
    {inside : ∀ y ∈ G.graph.realDomain, realOrdinaryGraphInput y (G.branch.value y) ∈ Q.core.realDomain}
    {R₁ : PacketRequest m n k b} {T : PacketTest F n b R₁} (E : PacketFlagEvaluation (G.slotCore Q restrict inside) T)
    {sign : Bool} {j : Fin m} {z : ℂ} (here : z ∈ (T.geometry.room sign j).domain) :
    MarkRule S G.old G.tag sign j (E.lift sign j) (T.input z) := by
  obtain ⟨r⟩ := (E.frameAt here j).1
  let rep : VectorRepresentativeAt (G.graph.atDepth sign j.castSucc) (E.lift sign j) (T.input z) :=
    ⟨r.representative.graph, r.contains.1, r.same_lift⟩
  obtain ⟨sheet, recorded, -⟩ := recordedGraph_selected (unique := G.scheme.unique) (R := G.actual)
    (B := G.branch) (L := L) (products := G.products) (real := G.real) rep
  exact (recorded.kept _ sheet.contains).1

/-- In the first band the lift of an evaluation of a solved slot is the tag of the graph without a path. -/
theorem seed_lift_first {Q : RealPacketField Tag F (n + q) (Fin.append b u)}
    {restrict : PacketRestriction S.context Q.core}
    {inside : ∀ y ∈ G.graph.realDomain, realOrdinaryGraphInput y (G.branch.value y) ∈ Q.core.realDomain}
    {R₁ : PacketRequest m n k b} {T : PacketTest F n b R₁} (E : PacketFlagEvaluation (G.slotCore Q restrict inside) T)
    (sign : Bool) : E.lift sign S.context.firstBand = ((G.tag, none) : PathLift Tag k) := by
  obtain ⟨z, here, -⟩ := exists_room_point T sign S.context.firstBand
    (lt_add_one (T.geometry.room sign S.context.firstBand).start)
  have rule := G.seed_markRule E here
  revert rule
  generalize E.lift sign S.context.firstBand = t
  obtain ⟨t₁, _ | ψ⟩ := t
  · intro rule
    exact Prod.ext rule.2 rfl
  · intro rule
    exact absurd rfl rule.1

/-- **The lift of an evaluation of a solved slot in a later band is the mark of the free path of the test**, by the
rigidity of free paths over the room of the band.
Source: `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:95–109,223–241,927–939,998–1004`. -/
theorem seed_lift_eq (rigid : RoomRigidity) {Q : RealPacketField Tag F (n + q) (Fin.append b u)}
    {restrict : PacketRestriction S.context Q.core}
    {inside : ∀ y ∈ G.graph.realDomain, realOrdinaryGraphInput y (G.branch.value y) ∈ Q.core.realDomain}
    {R₁ : PacketRequest m n k b} {T : PacketTest F n b R₁} (E : PacketFlagEvaluation (G.slotCore Q restrict inside) T)
    (rules : FollowsFreeRules T.path) (sign : Bool) {j : Fin m} (later : j ≠ S.context.firstBand) :
    E.lift sign j = pathMark G.old S.context.firstBand T.path.freeLog sign j := by
  obtain ⟨z₀, here₀, -⟩ := exists_room_point T sign j (lt_add_one (T.geometry.room sign j).start)
  have rule₀ := G.seed_markRule E here₀
  have every : ∀ z ∈ (T.geometry.room sign j).domain, MarkRule S G.old G.tag sign j (E.lift sign j) (T.input z) :=
    fun z here => G.seed_markRule E here
  revert rule₀ every
  generalize E.lift sign j = t
  obtain ⟨t₁, _ | ψ⟩ := t
  · intro rule₀
    exact absurd rule₀.1 later
  · intro rule₀ every
    obtain ⟨-, first, ⟨Qp, freeLog, tuned⟩, -⟩ := rule₀
    subst freeLog
    have near : ∀ᶠ u in atTop, ∀ z ∈ (T.geometry.room sign j).domain, z.re = u → ∃ z' : ℂ, |z'.im| < Real.pi ∧
        |(Complex.exp z').im| < Real.pi ∧ ∀ l, ‖Complex.exp (T.path.freeLog z l) - Complex.exp (Qp.freeLog z' l)‖ <
          ‖Complex.exp (Qp.freeLog z' l)‖ * Real.exp (-Real.exp (Real.exp (pathSize Qp.freeLog z'))) := by
      refine Eventually.of_forall fun _ z here _ => ?_
      obtain ⟨-, -, -, z', low, inner, close⟩ := every z here
      refine ⟨z', low, inner, fun l => ?_⟩
      have h := close l
      simpa only [PacketTest.input, Fin.append_right] using h
    have same := rigid T.geometry rules tuned.follows sign j near
    change ((t₁, some Qp.freeLog) : PathLift Tag k) = (G.old T.path.freeLog sign j, if j = S.context.firstBand then none
      else some T.path.freeLog)
    rw [if_neg later]
    refine Prod.ext ?_ (by rw [same])
    change t₁ = _
    rw [← same]
    exact first

/-- **The lifts of every evaluation of a solved slot on a family of tests with free rules are the marks of the free
paths**, by the rigidity of free paths over the rooms, as soon as the old marks of the first band are the tag of the
graph. Source: `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:95–109,223–241,927–939,998–1004`. -/
theorem seed_lifts_eq (rigid : RoomRigidity) {Q : RealPacketField Tag F (n + q) (Fin.append b u)}
    {restrict : PacketRestriction S.context Q.core}
    {inside : ∀ y ∈ G.graph.realDomain, realOrdinaryGraphInput y (G.branch.value y) ∈ Q.core.realDomain}
    {R₁ : PacketRequest m n k b} {T : PacketTest F n b R₁} (E : PacketFlagEvaluation (G.slotCore Q restrict inside) T)
    (rules : FollowsFreeRules T.path) (firstTag : ∀ sign, G.old T.path.freeLog sign S.context.firstBand = G.tag) :
    E.lift = fun sign j => pathMark G.old S.context.firstBand T.path.freeLog sign j := by
  funext sign j
  by_cases first : j = S.context.firstBand
  · subst first
    rw [G.seed_lift_first E sign]
    change ((G.tag, none) : PathLift Tag k) = (G.old T.path.freeLog sign S.context.firstBand,
      if S.context.firstBand = S.context.firstBand then none else some T.path.freeLog)
    rw [firstTag sign, if_pos rfl]
  · exact G.seed_lift_eq rigid E rules sign first

/-- **Every scalar is read at the marks of a solved chart** whose marks are those of the free paths: on every carried
angular family whose old marks of the first band are the tag of the graph, the lifts of every evaluation are the marks,
so every scalar has the same germs at both.
Source: `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:95–109,223–241,927–939,998–1004`. -/
theorem readsAtMarks_of_rigidity (rigid : RoomRigidity) {Q : RealPacketField Tag F (n + q) (Fin.append b u)}
    {restrict : PacketRestriction S.context Q.core}
    {inside : ∀ y ∈ G.graph.realDomain, realOrdinaryGraphInput y (G.branch.value y) ∈ Q.core.realDomain}
    (V' : ServedChart (G.slotCore Q restrict inside))
    (marks : V'.mark = fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
    (firstTag : ∀ {W : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b W ι), A.InAngularRooms →
      V'.carrier.Carries A → ∀ i sign, G.old (A.test i).path.freeLog sign S.context.firstBand = G.tag)
    (K : PacketCore G.graph.Lift F n b) : JointGrowth.ReadsAtMarks V'.carrier V'.mark K := by
  refine JointGrowth.ReadsAtMarks.of_marks (fun A angular carried seed i => ?_) K
  rw [marks]
  exact G.seed_lifts_eq rigid (seed i) (A.free_rules i) (firstTag A angular carried i)

/-- **Every scalar is read at the marks of a solved chart** whose marks are those of the free paths, on every carried
angular family whose old marks of the first band are the tag of the graph.
Source: `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:95–109,223–241,927–939,998–1004`. -/
theorem readsAtMarks_solved {Q : RealPacketField Tag F (n + q) (Fin.append b u)}
    {restrict : PacketRestriction S.context Q.core}
    {inside : ∀ y ∈ G.graph.realDomain, realOrdinaryGraphInput y (G.branch.value y) ∈ Q.core.realDomain}
    (V' : ServedChart (G.slotCore Q restrict inside))
    (marks : V'.mark = fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
    (firstTag : ∀ {W : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b W ι), A.InAngularRooms →
      V'.carrier.Carries A → ∀ i sign, G.old (A.test i).path.freeLog sign S.context.firstBand = G.tag)
    (K : PacketCore G.graph.Lift F n b) : JointGrowth.ReadsAtMarks V'.carrier V'.mark K :=
  G.readsAtMarks_of_rigidity roomRigidity V' marks firstTag K

/-- **The old marks of the first band are the tag of the graph** on every family carried by a served chart of the wide
chart: the family has real points of that chart, which lie in the wide room.
Source: `04-calculus.tex:95–109,663–694`. -/
theorem firstTag_of_chart {C' : PacketCore G.graph.Lift F n b} (V' : ServedChart C')
    (chart : V'.toWideChart.chart = G.wideChartCore) {R₁ : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R₁ ι) (carried : V'.carrier.Carries A) (i : ι) (sign : Bool) :
    G.old (A.test i).path.freeLog sign S.context.firstBand = G.tag := by
  obtain ⟨here, -⟩ := carried.references i ((A.test i).workingAnchor - R₁.backstep + 1) (by linarith)
  change _ ∈ V'.toWideChart.chart.realDomain at here
  rw [chart] at here
  exact G.first_tag here _ sign

/-- **Every scalar is read at the marks of a solved chart of the wide chart** whose marks are those of the free paths.
Source: `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:95–109,223–241,927–939,998–1004`. -/
theorem readsAtMarks_of_chart {Q : RealPacketField Tag F (n + q) (Fin.append b u)}
    {restrict : PacketRestriction S.context Q.core}
    {inside : ∀ y ∈ G.graph.realDomain, realOrdinaryGraphInput y (G.branch.value y) ∈ Q.core.realDomain}
    (V' : ServedChart (G.slotCore Q restrict inside))
    (marks : V'.mark = fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
    (chart : V'.toWideChart.chart = G.wideChartCore) (K : PacketCore G.graph.Lift F n b) :
    JointGrowth.ReadsAtMarks V'.carrier V'.mark K :=
  G.readsAtMarks_solved V' marks (fun A _ carried i sign => G.firstTag_of_chart V' chart A carried i sign) K

end SheetGraph

#print axioms roomRigidity
#print axioms SheetGraph.readsAtMarks_solved
#print axioms SheetGraph.firstTag_of_chart
#print axioms SheetGraph.readsAtMarks_of_chart
#print axioms SheetGraph.seed_lifts_eq
#print axioms SheetGraph.readsAtMarks_of_rigidity
#print axioms SheetGraph.exists_room_point
#print axioms SheetGraph.seed_markRule
#print axioms SheetGraph.seed_lift_first
#print axioms SheetGraph.seed_lift_eq

end Hilbert16.CleanRoom
