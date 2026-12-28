import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.SectionScale
import Hilbert16.CleanRoom.SolveMonomials
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.EliminationCharts.AdjustedPacketBackgrounds
/-! A row that depends on the added ordinary block alone is unchanged by a solve step.
Source: `04-calculus.tex:1107–1137`. -/
set_option autoImplicit false
noncomputable section
namespace Hilbert16.CleanRoom
open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {indices : Fin q → Fin (d + 1)} {ready : Stage.SolverReady Y} {reg : Stage.Regular Y indices}

/-- The real background after a solve is the old one along the graph. -/
theorem solved_background (J : Stage.Solution Y indices ready reg) (i : Fin m) (dep : i ∉ range F.freeNode)
    {y : Space (n + k)} (hy : y ∈ (J.scalar 0).core.realDomain)
    (old : realOrdinaryGraphInput y (J.2.1.value y) ∈ (Y 0).core.realDomain) :
    (J.scalar 0).core.realBackgroundFunction y i =
      (Y 0).core.realBackgroundFunction (realOrdinaryGraphInput y (J.2.1.value y)) i := by
  have new := packet_real_scale_dependency (J.scalar 0).core hy i dep
  have prior := packet_real_scale_dependency (Y 0).core old i dep
  have eq : (J.scalar 0).core.realScaleFunction y =
      (Y 0).core.realScaleFunction (realOrdinaryGraphInput y (J.2.1.value y)) := by
    rw [← RealPacketField.scale_eq_real _ _ hy, ← RealPacketField.scale_eq_real _ _ old]
    exact scalar_scale_eq J 0 hy
  rw [eq] at new
  linarith

/-- The added block comes first, so the graph of a solve does not move it. A row that depends on the added block alone is
therefore the same function after the solve. -/
theorem solved_row (J : Stage.Solution Y indices ready reg) (i : Fin m) (dep : i ∉ range F.freeNode) {e : ℕ} (he : e ≤ n)
    (f : Space e → ℝ)
    (row : ∀ x ∈ (Y 0).core.realDomain, (Y 0).core.realBackgroundFunction x i =
      f fun j => packetOrdinaryInput x (Fin.castAdd q (Fin.castLE he j)))
    {y : Space (n + k)} (hy : y ∈ (J.scalar 0).core.realDomain)
    (old : realOrdinaryGraphInput y (J.2.1.value y) ∈ (Y 0).core.realDomain) :
    (J.scalar 0).core.realBackgroundFunction y i = f fun j => packetOrdinaryInput y (Fin.castLE he j) := by
  rw [solved_background J i dep hy old, row _ old]
  refine congrArg f (funext fun j => ?_)
  simp [packetOrdinaryInput, realOrdinaryGraphInput]
end Hilbert16.CleanRoom
#print axioms Hilbert16.CleanRoom.solved_background
#print axioms Hilbert16.CleanRoom.solved_row
