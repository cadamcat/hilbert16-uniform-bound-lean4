import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RootRoom
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.CleanRoom.Calculus.GraphProductRoom
import Hilbert16.CleanRoom.Calculus.SolvedEvaluation
import Hilbert16.CleanRoom.Calculus.SolvedTest
import Hilbert16.CleanRoom.Calculus.PulledCore
import Hilbert16.CleanRoom.Calculus.FrameMembers
import Hilbert16.CleanRoom.Calculus.SolvedPhase
import Hilbert16.CleanRoom.Calculus.SolvedRequests
import Hilbert16.CleanRoom.Calculus.SolvedThresholds
import Hilbert16.CleanRoom.Calculus.StripVerticalJets
import Hilbert16.CleanRoom.Calculus.TrialGrowth
/-! # The solved slot of an old scalar on the graph of recorded sheets

An old scalar which restricts the context and whose room holds the real graph inputs, pulled back along the recorded
sheets, is a pulled slot of the graph. The pullbacks of the backgrounds and logarithms of the old chart are its own,
and its free room is that of the graph: the free room of the context cut to a far region.
Source: `04-calculus.tex:46–77,95–127,210–241,905–1004,1068–1105`. -/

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

/-- The free room of the graph is the free room of the context cut to a far region. -/
theorem graph_freeDomain : G.graph.freeDomain = S.context.freeDomain ∩ farFree F G.level := by
  rw [← G.free]
  rfl

end SheetGraph

end Hilbert16.CleanRoom
