import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SlowCharts
import Hilbert16.CleanRoom.Calculus.WideBranchRays
import Hilbert16.CleanRoom.Calculus.WideReads
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
/-! # The backgrounds of the wide chart of the solved slots are slow

The real backgrounds of the wide chart are those of the context chart of the wide frame at the wide real branch, and
the free room of the wide chart lies in the free room of the wide square. So the slow backgrounds of the wide frame
pass to the wide chart along the rays of the wide branch.
Source: `04-calculus.tex:46–77,663–694,795–855,943–967`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {T₀ : Type} {n₀ : ℕ} {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- The free room of the wide chart lies in the free room of the wide square. -/
theorem wideChartCore_free_inside : G.wideChartCore.freeDomain ⊆ X.square.context.freeDomain := by
  intro p hp
  change p ∈ farFree F G.level at hp
  have hy : Fin.append b p ∈ productSet G.box (farFree F G.level) :=
    ⟨by simpa only [packetOrdinaryInput, Fin.append_left] using G.box_contains,
      by simpa only [packetFreeInput, Fin.append_right] using hp⟩
  have src := G.wide_source hy
  have h := G.room.context_room _ src _ (G.room.root_room G.wide src)
  have h2 := ((X.square.context.real_domain_product _).mp h).2
  simpa only [realOrdinaryGraphInput, packetFreeInput, Fin.append_right] using h2

/-- The wide chart of the solved slots has slow backgrounds.
Source: `04-calculus.tex:46–77,663–694,795–855,943–967`. -/
theorem wideChartCore_slow (anchors : PacketRegimeWitness C₀) : SlowBackgrounds G.wideChartCore := by
  have slowSquare : SlowBackgrounds X.square.context := by
    rw [X.context]
    exact W.slow.recut X.inside
  refine CoreSquare.slowBackgrounds_of_branch X.square (X.reads.points anchors) slowSquare anchors G.room G.wide
    G.wideChartCore (fun y hy => G.wide_source hy) G.wideChartCore_free_inside fun x _ => ?_
  show W.chart.realBackgroundFunction (realOrdinaryGraphInput x (G.wide.value x)) =
    X.square.context.realBackgroundFunction (realOrdinaryGraphInput x (G.wide.value x))
  rw [X.context]
  rfl

end SheetGraph

#print axioms SheetGraph.wideChartCore_slow

end Hilbert16.CleanRoom
