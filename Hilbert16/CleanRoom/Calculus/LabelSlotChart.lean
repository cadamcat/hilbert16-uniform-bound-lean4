import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.LabelPull
import Hilbert16.CleanRoom.Calculus.PulledCore
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedBandJets
import Hilbert16.CleanRoom.Calculus.SolvedSlotCore
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # Served charts of the solved slots pulled by label

The backgrounds, logarithms and real data of a pull by label are those of the old chart, whatever the functions at the
labels are. So the solved slot of an old scalar pulled by label is a served chart which grows on its frame exactly when
the slot pulled at the same labels is, and it has the same wide chart.
Source: `04-calculus.tex:46–77,95–127,210–241,663–694,905–1004,1009–1058,1068–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {T₀ : Type} {n₀ : ℕ} {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀}
variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

namespace SheetGraph

variable (G : SheetGraph X L weight) (Q : RealPacketField Tag F (n + q) (Fin.append b u))
  (restrict : PacketRestriction S.context Q.core) (Φ : Stage.LabelFunctions G.graph Q.core.toPacketAtlas)
  (Ψ : ∀ l, Stage.LabelFunctions G.graph (Q.core.backgroundAtlas l))
  (zero : ∀ sign (j l : Fin m), (Ψ l).raw sign ⟨j.castSucc, 0⟩ = (Q.core.backgroundAtlas l).raw sign ⟨j.castSucc, 0⟩)
  (positive : ∀ l, (Ψ l).tree.array.IsPositive)
  (nonnegative : ∀ l sign (j : Fin m) a, a ∈ (Ψ l).tree.children sign j 0 → 0 ≤ a)
  (inside : ∀ y ∈ G.graph.realDomain, realOrdinaryGraphInput y (G.branch.value y) ∈ Q.core.realDomain)

/-- The solved slot of an old scalar pulled by label, on the room of the graph. -/
def labelSlot : PacketCore G.graph.Lift F n b :=
  Stage.labelCore G.graph (Stage.graphPullRoom G.graph) G.markPath Q.core Φ Ψ zero positive nonnegative inside fun y hy => by
    rw [restrict.lift]
    exact (G.graph.real_lift y hy.1 hy.2).symm

theorem labelSlot_background :
    (G.labelSlot Q restrict Φ Ψ zero positive nonnegative inside).background =
      fun sign (j l : Fin m) => (G.graph.atDepth sign j.castSucc).pullback G.graph.erase (Q.core.background sign j l) :=
  rfl

theorem labelSlot_logarithm :
    (G.labelSlot Q restrict Φ Ψ zero positive nonnegative inside).logarithm =
      fun sign (j l : Fin m) => (G.graph.atDepth sign j.castSucc).pullback G.graph.erase (Q.core.logarithm sign j l) :=
  rfl

/-- The pulled backgrounds of the old chart are those of the slot pulled by label. -/
def labelSlot_backgrounds (sign : Bool) (j l : Fin m) :
    LocalLiftedInclusion (solvedBackgrounds G sign j l)
      ((G.labelSlot Q restrict Φ Ψ zero positive nonnegative inside).background sign j l) := by
  unfold solvedBackgrounds
  show LocalLiftedInclusion _ ((G.graph.atDepth sign j.castSucc).pullback G.graph.erase (Q.core.background sign j l))
  rw [W.background, restrict.background]
  exact Stage.LocalLiftedInclusion.self _

/-- The pulled logarithms of the old chart are those of the slot pulled by label. -/
def labelSlot_logarithms (sign : Bool) (j l : Fin m) :
    LocalLiftedInclusion (solvedLogarithms G sign j l)
      ((G.labelSlot Q restrict Φ Ψ zero positive nonnegative inside).logarithm sign j l) := by
  unfold solvedLogarithms
  show LocalLiftedInclusion _ ((G.graph.atDepth sign j.castSucc).pullback G.graph.erase (Q.core.logarithm sign j l))
  rw [W.logarithm, restrict.logarithm]
  exact Stage.LocalLiftedInclusion.self _

/-- When the free room of the context holds a far region, so does that of the slot pulled by label. -/
theorem labelSlot_far {level : ℝ} (level0 : 0 ≤ level) (contextFar : farFree F level ⊆ S.context.freeDomain) :
    farFree F (max level G.level) ⊆ (G.labelSlot Q restrict Φ Ψ zero positive nonnegative inside).freeDomain := by
  change farFree F (max level G.level) ⊆ G.graph.freeDomain
  rw [graph_freeDomain]
  exact subset_inter ((farFree_mono F level0 (le_max_left _ _)).trans contextFar)
    (farFree_mono F G.level_nonneg (le_max_right _ _))

/-- The solved slot pulled by label has a wide frame as soon as the wide chart of the graph is served and has slow
backgrounds. Source: `04-calculus.tex:46–77,210–241,663–694,905–1004`. -/
theorem labelSlot_wideFrame (slow : SlowBackgrounds G.wideChartCore) (served : ChartFrameServed G.wideChartCore) :
    WideFrame (G.labelSlot Q restrict Φ Ψ zero positive nonnegative inside) := by
  obtain ⟨V⟩ := G.slotCore_wideFrame Q restrict inside slow served
  exact ⟨{
    chart := V.chart
    background := V.background
    logarithm := V.logarithm
    lift := V.lift
    level := V.level
    level_nonneg := V.level_nonneg
    region := V.region
    slow := V.slow
    served := V.served }⟩

end SheetGraph

#print axioms SheetGraph.labelSlot_wideFrame

end Hilbert16.CleanRoom
