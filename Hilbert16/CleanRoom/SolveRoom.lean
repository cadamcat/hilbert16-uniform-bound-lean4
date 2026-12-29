import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.RoomNear
/-! # Rooms after a regular solve at displaced free inputs

The room of the solved chart contains the erased points of every old
regime along a tail. Displaced points of the old room near the anchors
form such a regime along a subsequence, so the solved room retains
them at once. Source: `04-calculus.tex:223–241,998–1105`,
`05-elimination.tex:96–98,495–506`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Stage.Solution

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {indices : Fin q → Fin (d + 1)} {ready : SolverReady Y} {reg : Regular Y indices}
  (J : Solution Y indices ready reg)

theorem eraseGraphState_append (v : Space k) :
    eraseGraphState (Fin.append (Fin.append b u) v : Space ((n + q) + k)) = Fin.append b v := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [eraseGraphState, Fin.append_left]
  · simp only [eraseGraphState, Fin.append_right]

end Hilbert16.CleanRoom.Stage.Solution
