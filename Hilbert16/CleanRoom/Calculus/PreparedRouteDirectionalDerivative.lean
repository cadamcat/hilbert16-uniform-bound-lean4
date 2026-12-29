import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
/-! # The prepared repeated derivative in the selected direction -/

noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft Hilbert16.LocalElimination Hilbert16.EliminationCharts

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop}

theorem derivative_power_wellFormed (i : Fin (d + 1)) (z : Fin n) (p : ℕ) :
    Stage.wellFormed Y B ((PacketFormula.deriv z)^[p] (.base i)) := by
  induction p with
  | zero => trivial
  | succ p ih =>
    rw [Function.iterate_succ_apply']
    exact ih

end Hilbert16.CleanRoom.PacketFormula
