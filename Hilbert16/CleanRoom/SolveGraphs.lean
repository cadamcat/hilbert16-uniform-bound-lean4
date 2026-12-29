import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.BranchGraph
/-! # The implicit graphs of a replayed solve

The branch of a solve is an implicit graph of its slot fields along the
graph insertion. The center solve read through the selection is an
implicit graph on the lifted source with the same linear parts as the
lifted solve. So the pointwise comparison of implicit graphs applies to
the two roots at every lifted source point.
Source: `04-calculus.tex:675–687,943–953`, `05-elimination.tex:319–332,528–556`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ImplicitRoots

section Solution

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {indices : Fin q → Fin (d + 1)} {ready : Stage.SolverReady Y} {reg : Stage.Regular Y indices}

/-- The fields of the solved equations. -/
def solveFields (Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u))
    (indices : Fin q → Fin (d + 1)) (ready : Stage.SolverReady Y) (reg : Stage.Regular Y indices)
    (z : Space ((n + q) + k)) : Space q :=
  fun l => ((Stage.system Y indices ready reg).field l).value z

theorem solveFields_contDiffOn (order : ℕ) :
    ContDiffOn ℝ order (solveFields Y indices ready reg) (Y 0).core.realDomain := by
  refine contDiffOn_pi.2 fun l => ?_
  intro z hz
  have hz' : z ∈ (Y (indices l)).core.realDomain := (ready.2.2.2 (indices l)).symm.subset hz
  exact (((Stage.system Y indices ready reg).field l).analytic z hz').contDiffAt.contDiffWithinAt

/-- On the room of the chart, the fields of the solved equations are the
slots they read. -/
theorem solveFields_eq {z : Space ((n + q) + k)} (hz : z ∈ (Y 0).core.realDomain) (l : Fin q) :
    solveFields Y indices ready reg z l = (Y (indices l)).value z :=
  Stage.equation_value Y indices ready reg l z hz

end Solution

section Replay

variable {TU : Type} {MU NU KU dU q : ℕ} {GU : FlagSignature MU KU} {bU : Space NU}
  {u : Space q} {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {idx : Fin q → Fin (dU + 1)} {readyU : Stage.SolverReady YU} {regU : Stage.Regular YU idx}

end Replay

end Hilbert16.CleanRoom
