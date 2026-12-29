import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.BranchGraph
import Hilbert16.CleanRoom.SolveRegular
import Hilbert16.CleanRoom.TrackingChange
/-! # Differentiating the selected system at the graph

The equation indices of the actual solve determine both blocks
of the differential. Differentiating the zero identities gives
the linear system for each derivative of the selected branch.
Source: `04-calculus.tex:197–221,675–687,943–953`, `05-elimination.tex:319–332`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationNumerics

variable {n k q : ℕ}

theorem unknown_single (j : Fin k) (n : ℕ) :
    unkIncl n k (Pi.single j 1) = Pi.single (Fin.natAdd n j) 1 := by
  funext i
  refine Fin.addCases (fun t => ?_) (fun t => ?_) i
  · have ne : Fin.castAdd k t ≠ Fin.natAdd n j := by
      simp only [Ne, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
      omega
    simp [ne]
  · by_cases eq : t = j <;> simp [eq]

namespace Stage.Solution

variable {Tag : Type} {m d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {idx : Fin q → Fin (d + 1)} {ready : SolverReady Y} {reg : Regular Y idx}
  (J : Solution Y idx ready reg) {x : Space (n + k)}

end Stage.Solution
end Hilbert16.CleanRoom
