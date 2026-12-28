import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RootRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.GraphProductRoom
import Hilbert16.CleanRoom.Calculus.PulledCore
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedBandJets
import Hilbert16.CleanRoom.Calculus.SolvedCore
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The solved slot of an old scalar on the graph of recorded sheets

An old scalar which restricts the context and whose room holds the real graph inputs, pulled back along the recorded
sheets, is a pulled slot of the graph. The pullbacks of the backgrounds and logarithms of the old chart are its own,
and its free room is that of the graph: the free room of the context cut to a far region.
Source: `04-calculus.tex:46–77,95–127,210–241,905–1004,1068–1105`. -/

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

variable (G : SheetGraph X L weight)

/-- The real graph inputs of the room of the graph lie in the room of the context. -/
theorem graphPoint_context {y : Space (n + k)} (hy : y ∈ G.graph.realDomain) :
    realOrdinaryGraphInput y (G.branch.value y) ∈ S.context.realDomain := by
  have src := G.graph.source_room y hy.1 hy.2
  exact G.actual.context_room y src _ (G.actual.root_room G.branch src)

/-- The free room of the graph is the free room of the context cut to a far region. -/
theorem graph_freeDomain : G.graph.freeDomain = S.context.freeDomain ∩ farFree F G.level := by
  rw [← G.free]
  rfl

/-- The pulled slot of an old scalar which restricts the context and whose room holds the real graph inputs. -/
def slotCore (Q : RealPacketField Tag F (n + q) (Fin.append b u)) (restrict : PacketRestriction S.context Q.core)
    (inside : ∀ y ∈ G.graph.realDomain, realOrdinaryGraphInput y (G.branch.value y) ∈ Q.core.realDomain) :
    PacketCore G.graph.Lift F n b :=
  Stage.pulledCore G.graph G.markPath Q.core inside fun y hy => by
    rw [restrict.lift]
    exact (G.graph.real_lift y hy.1 hy.2).symm

theorem slotCore_slot (Q : RealPacketField Tag F (n + q) (Fin.append b u))
    (restrict : PacketRestriction S.context Q.core)
    (inside : ∀ y ∈ G.graph.realDomain, realOrdinaryGraphInput y (G.branch.value y) ∈ Q.core.realDomain) :
    Stage.PulledSlot G.graph Q (G.slotCore Q restrict inside) :=
  Stage.pulledCore_slot G.graph G.markPath Q restrict inside

/-- The pulled backgrounds of the old chart are those of the slot. -/
def slotCore_backgrounds (Q : RealPacketField Tag F (n + q) (Fin.append b u))
    (restrict : PacketRestriction S.context Q.core)
    (inside : ∀ y ∈ G.graph.realDomain, realOrdinaryGraphInput y (G.branch.value y) ∈ Q.core.realDomain)
    (sign : Bool) (j l : Fin m) :
    LocalLiftedInclusion (solvedBackgrounds G sign j l) ((G.slotCore Q restrict inside).background sign j l) := by
  unfold solvedBackgrounds
  show LocalLiftedInclusion _ ((G.graph.atDepth sign j.castSucc).pullback G.graph.erase (Q.core.background sign j l))
  rw [W.background, restrict.background]
  exact Stage.LocalLiftedInclusion.self _

/-- The pulled logarithms of the old chart are those of the slot. -/
def slotCore_logarithms (Q : RealPacketField Tag F (n + q) (Fin.append b u))
    (restrict : PacketRestriction S.context Q.core)
    (inside : ∀ y ∈ G.graph.realDomain, realOrdinaryGraphInput y (G.branch.value y) ∈ Q.core.realDomain)
    (sign : Bool) (j l : Fin m) :
    LocalLiftedInclusion (solvedLogarithms G sign j l) ((G.slotCore Q restrict inside).logarithm sign j l) := by
  unfold solvedLogarithms
  show LocalLiftedInclusion _ ((G.graph.atDepth sign j.castSucc).pullback G.graph.erase (Q.core.logarithm sign j l))
  rw [W.logarithm, restrict.logarithm]
  exact Stage.LocalLiftedInclusion.self _

/-- The slots of a list of old scalars which restrict the context share the frame of the graph.
Source: `04-calculus.tex:223–241`. -/
theorem slotCores_shared {s : ℕ} [NeZero s] (Q : Fin s → RealPacketField Tag F (n + q) (Fin.append b u))
    (restrict : ∀ i, PacketRestriction S.context (Q i).core)
    (inside : ∀ i, ∀ y ∈ G.graph.realDomain,
      realOrdinaryGraphInput y (G.branch.value y) ∈ (Q i).core.realDomain) :
    Stage.SharedFrame (fun i => G.slotCore (Q i) (restrict i) (inside i)) := by
  intro i
  refine ⟨?_, ?_, rfl⟩
  · funext l
    show Stage.pulledAtlas G.graph ((Q i).core.backgroundAtlas l) =
      Stage.pulledAtlas G.graph ((Q 0).core.backgroundAtlas l)
    rw [(restrict i).backgroundAtlas, (restrict 0).backgroundAtlas]
  · funext sign j l
    show (G.graph.atDepth sign j.castSucc).pullback G.graph.erase ((Q i).core.logarithm sign j l) =
      (G.graph.atDepth sign j.castSucc).pullback G.graph.erase ((Q 0).core.logarithm sign j l)
    rw [(restrict i).logarithm, (restrict 0).logarithm]

/-- When the free room of the context holds a far region, so does that of the slot. -/
theorem slotCore_far (Q : RealPacketField Tag F (n + q) (Fin.append b u))
    (restrict : PacketRestriction S.context Q.core)
    (inside : ∀ y ∈ G.graph.realDomain, realOrdinaryGraphInput y (G.branch.value y) ∈ Q.core.realDomain)
    {level : ℝ} (level0 : 0 ≤ level) (contextFar : farFree F level ⊆ S.context.freeDomain) :
    farFree F (max level G.level) ⊆ (G.slotCore Q restrict inside).freeDomain := by
  change farFree F (max level G.level) ⊆ G.graph.freeDomain
  rw [graph_freeDomain]
  exact subset_inter ((farFree_mono F level0 (le_max_left _ _)).trans contextFar)
    (farFree_mono F G.level_nonneg (le_max_right _ _))

end SheetGraph

#print axioms SheetGraph.slotCore_slot
#print axioms SheetGraph.slotCores_shared
#print axioms SheetGraph.slotCore_far

end Hilbert16.CleanRoom
