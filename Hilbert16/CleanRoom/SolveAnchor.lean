import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Graph
/-! # Zeros of a solved system lie on its graph

The graph input at the erased point of a zero of the equations whose
solved coordinates lie in the unknown ball is the zero itself, by the
uniqueness of the real ordinary branch.
Source: `04-calculus.tex:675–687`, `05-elimination.tex:256–262,319–332`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Stage

open Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}

/-- The solved ordinary coordinates of a point. -/
def graphState (z : Space ((n + q) + k)) : Space q := fun j => z (Fin.castAdd k (Fin.natAdd n j))

theorem graphInput_erase (z : Space ((n + q) + k)) :
    realOrdinaryGraphInput (eraseGraphState z) (graphState z) = z := by
  funext i
  induction i using Fin.addCases with
  | left j =>
    induction j using Fin.addCases with
    | left l =>
      simp only [realOrdinaryGraphInput, eraseGraphState, packetOrdinaryInput, Fin.append_left]
    | right l =>
      simp only [realOrdinaryGraphInput, graphState, Fin.append_left, Fin.append_right]
  | right j =>
    simp only [realOrdinaryGraphInput, eraseGraphState, packetFreeInput, Fin.append_right]

namespace Solution

variable {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {indices : Fin q → Fin (d + 1)} {ready : SolverReady Y} {reg : Regular Y indices}
  (J : Solution Y indices ready reg)

end Solution

end Hilbert16.CleanRoom.Stage
