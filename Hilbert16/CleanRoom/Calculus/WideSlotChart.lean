import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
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
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchScheme
import Hilbert16.CleanRoom.Calculus.CoherentBandAtlas
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.RecordedGraph
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SheetRules
import Hilbert16.CleanRoom.Calculus.SolvedSlotCore
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
/-! # The wide chart of the solved slots

The recorded sheets of the graph read the wide real branch at one mark over the whole wide room. So the context chart
of the wide frame, pulled back along the same sheets on the wide room, is a core whose backgrounds and logarithms are
those of every solved slot, whose real determination is theirs on the room of the graph, and whose free room is a whole
far region. It is a wide chart of the solved slots as soon as it is served and its backgrounds are slow.
Source: `04-calculus.tex:46–77,93–109,210–241,675–687,905–1004,1068–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- The first-band sheets of the graph read the wide branch at the mark of the wide room. -/
theorem wideFirstBand (sign : Bool) {y : Space (n + k)} (hy : packetOrdinaryInput y ∈ G.box)
    (hw : packetFreeInput y ∈ farFree F G.level) :
    ∃ r : VectorRepresentativeAt (G.graph.atDepth sign S.context.firstBand.castSucc) (G.tag, none) (complexify y),
      r.value = complexify (G.wide.value y) := by
  obtain ⟨sheet, recorded, value⟩ := G.wideReal sign y hy hw
  have e : G.graph.atDepth sign S.context.firstBand.castSucc =
      coherentBandAtlas (fun a : RecordedIndex S G.centre G.rule sign S.context.firstBand => a.sheet)
        RecordedIndex.mark (RecordedIndex.agree G.scheme.unique) :=
    recordedGraph_atDepth sign S.context.firstBand
  rw [e]
  exact ⟨⟨⟨((G.tag, none), ⟨_, sheet⟩), recorded⟩, sheet.contains, rfl⟩, value⟩

/-- The wide room with the wide branch, read by the sheets of the graph at the mark of the wide room.
Source: `04-calculus.tex:93–109,233–241,675–687,905–922`. -/
def wideRoom : Stage.PullRoom G.graph where
  ordinaryDomain := G.box
  ordinary_open := G.box_open
  ordinary_contains := G.box_contains
  freeDomain := farFree F G.level
  free_open := isOpen_farFree F G.level
  value := G.wide.value
  analytic y h₁ h₂ := G.wide.analytic y (G.wide_source ⟨h₁, h₂⟩)
  realLift _ := (G.tag, none)
  realLift_fixed y _ _ := ⟨univ, isOpen_univ, mem_univ _, fun _ _ => rfl⟩
  real_central y h₁ h₂ := by
    obtain ⟨r, hr⟩ := G.wideFirstBand true h₁ h₂
    obtain ⟨_, s, -, yW, -, Ws, tag, eq⟩ := (G.graph.firstToCentral true).represented r.representative _ r.contains
    exact ⟨⟨s, Ws yW, tag.trans r.same_lift⟩, (eq yW).symm.trans hr⟩
  realFirstBand sign y h₁ h₂ := G.wideFirstBand sign h₁ h₂

/-- The real graph inputs of the wide room lie in the room of the context chart of the wide frame. -/
theorem wide_inside {y : Space (n + k)} (hy : y ∈ G.wideRoom.realDomain) :
    realOrdinaryGraphInput y (G.wide.value y) ∈ W.chart.realDomain := by
  have src : y ∈ G.room.problem.sourceDomain := G.wide_source hy
  have h := G.room.context_room y src _ (G.room.root_room G.wide src)
  rw [X.context] at h
  exact X.inside.2.2.2 h

/-- The context chart of the wide frame pulled back along the sheets of the graph on the wide room.
Source: `04-calculus.tex:46–77,90–158,210–241,905–1004`. -/
def wideChartCore : PacketCore G.graph.Lift F n b :=
  Stage.pulledCoreOn G.graph G.wideRoom G.markPath W.chart (fun _ hy => G.wide_inside hy) (fun y hy => G.wideTagged y hy)

theorem wideChartCore_freeDomain : G.wideChartCore.freeDomain = farFree F G.level := rfl

/-- The backgrounds of the wide chart are those of every solved slot. -/
theorem wideChartCore_background (Q : RealPacketField Tag F (n + q) (Fin.append b u))
    (restrict : PacketRestriction S.context Q.core)
    (inside : ∀ y ∈ G.graph.realDomain, realOrdinaryGraphInput y (G.branch.value y) ∈ Q.core.realDomain) :
    G.wideChartCore.background = (G.slotCore Q restrict inside).background := by
  show (fun sign (j l : Fin m) => (G.graph.atDepth sign j.castSucc).pullback G.graph.erase (W.chart.background sign j l)) =
    fun sign (j l : Fin m) => (G.graph.atDepth sign j.castSucc).pullback G.graph.erase (Q.core.background sign j l)
  rw [W.background, restrict.background]

/-- The logarithms of the wide chart are those of every solved slot. -/
theorem wideChartCore_logarithm (Q : RealPacketField Tag F (n + q) (Fin.append b u))
    (restrict : PacketRestriction S.context Q.core)
    (inside : ∀ y ∈ G.graph.realDomain, realOrdinaryGraphInput y (G.branch.value y) ∈ Q.core.realDomain) :
    G.wideChartCore.logarithm = (G.slotCore Q restrict inside).logarithm := by
  show (fun sign (j l : Fin m) => (G.graph.atDepth sign j.castSucc).pullback G.graph.erase (W.chart.logarithm sign j l)) =
    fun sign (j l : Fin m) => (G.graph.atDepth sign j.castSucc).pullback G.graph.erase (Q.core.logarithm sign j l)
  rw [W.logarithm, restrict.logarithm]

/-- On the room of the graph the real determination of the wide chart is that of every solved slot. -/
theorem wideChartCore_lift (Q : RealPacketField Tag F (n + q) (Fin.append b u))
    (restrict : PacketRestriction S.context Q.core)
    (inside : ∀ y ∈ G.graph.realDomain, realOrdinaryGraphInput y (G.branch.value y) ∈ Q.core.realDomain) :
    ∀ y ∈ (G.slotCore Q restrict inside).realDomain,
      G.wideChartCore.realLift y = (G.slotCore Q restrict inside).realLift y := by
  intro y hy
  have src : y ∈ G.actual.problem.sourceDomain := G.graph.source_room y hy.1 hy.2
  show ((G.tag, none) : PathLift Tag k) =
    (S.context.realLift (realOrdinaryGraphInput y (G.branch.value y)), none)
  rw [G.tagged y src]

/-- The solved slot of an old scalar which restricts the context has a wide frame as soon as the wide chart of the
graph is served and has slow backgrounds. Source: `04-calculus.tex:46–77,210–241,663–694,905–1004`. -/
theorem slotCore_wideFrame (Q : RealPacketField Tag F (n + q) (Fin.append b u))
    (restrict : PacketRestriction S.context Q.core)
    (inside : ∀ y ∈ G.graph.realDomain, realOrdinaryGraphInput y (G.branch.value y) ∈ Q.core.realDomain)
    (slow : SlowBackgrounds G.wideChartCore) (served : ChartFrameServed G.wideChartCore) :
    WideFrame (G.slotCore Q restrict inside) :=
  ⟨{ chart := G.wideChartCore
     background := G.wideChartCore_background Q restrict inside
     logarithm := G.wideChartCore_logarithm Q restrict inside
     lift := G.wideChartCore_lift Q restrict inside
     level := G.level
     level_nonneg := G.level_nonneg
     region := subset_rfl
     slow := slow
     served := served }⟩

end SheetGraph

#print axioms SheetGraph.wideRoom
#print axioms SheetGraph.wideChartCore
#print axioms SheetGraph.slotCore_wideFrame

end Hilbert16.CleanRoom
