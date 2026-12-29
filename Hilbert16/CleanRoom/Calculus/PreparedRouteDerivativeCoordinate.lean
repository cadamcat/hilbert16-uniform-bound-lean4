import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.BoundedCut
import Hilbert16.CleanRoom.Calculus.PreparedRouteStore
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Direction
/-! # The prepared regular derivative coordinate -/

noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft Hilbert16.EliminationCharts

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop}

theorem derivative_germ_regular {g : Space n → ℝ} (an : AnalyticAt ℝ g b) (z : Fin n) (p : ℕ)
    (lower : iteratedFDeriv ℝ p g b (fun _ => Pi.single z 1) = 0)
    (top : iteratedFDeriv ℝ (p + 1) g b (fun _ => Pi.single z 1) ≠ 0) :
    let w := ambientJet (List.replicate p z) g
    w b = 0 ∧ fderiv ℝ w b (Pi.single z 1) ≠ 0 := by
  refine ⟨(repeated_jet an z p).trans lower, ?_⟩
  have derivative := (repeated_jet an z (p + 1)).trans_ne top
  erw [List.replicate_succ] at derivative
  exact derivative

end Hilbert16.CleanRoom.PacketFormula
