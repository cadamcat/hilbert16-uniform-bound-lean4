import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.BranchCenter
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.TrackGrowth
/-! # The solved equations read with frozen free inputs

A solve of the center chart is replayed by the solve of the lifted chart
on the image slots. Read with the frozen free inputs of a lifted anchor,
the lifted equations are the lifted slots along the frozen graph map, and
the center equations, read through the selection, are the center slots
along the selected frozen graph map. The selection extends by the identity
on the solved block.
Source: `04-calculus.tex:675–687`, `05-elimination.tex:319–332,475–571`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The extended selection reads a graph input as the graph input of the
selected source point. -/
theorem select_graphInput {n n' k k' q : ℕ} (σ : Fin n → Fin n') (τ : Fin k → Fin k')
    (y : Space (n' + k')) (v : Space q) :
    select (passiveSigma σ q) τ (realOrdinaryGraphInput y v) =
      realOrdinaryGraphInput (select σ τ y) v :=
  select_passiveInsert σ τ y v

end Hilbert16.CleanRoom
