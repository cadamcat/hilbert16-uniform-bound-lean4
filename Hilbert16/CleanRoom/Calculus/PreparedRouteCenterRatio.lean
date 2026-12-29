import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Hilbert16.CleanRoom.Calculus.PreparedRouteFrozenLimit
/-! # The transverse ratio at the selected prepared unit -/

noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop}

/-- The selected positive monomial at the center, with its exponent
divided by twice the common Taylor multiple.
Source: `05-elimination.tex:750–759`. -/
def preparedCenterRoot (Q : RealPacketField Tag F n b)
    (ν : Retest.FlagExponent m) (l : ℕ) (x : Space (n + k)) : ℝ :=
  Q.monomial ν x ^ (1 / (2 * (l : ℝ)))

/-- The selected width raised to its defining even power reads the original monomial. -/
theorem prepared_centerRoot_power (Q : RealPacketField Tag F n b)
    (ν : Retest.FlagExponent m) {l : ℕ} (hl : 0 < l) (x : Space (n + k)) :
    preparedCenterRoot Q ν l x ^ (2 * l) = Q.monomial ν x := by
  have pos : 0 < Q.monomial ν x := Real.exp_pos _
  unfold preparedCenterRoot
  rw [← Real.rpow_natCast, ← Real.rpow_mul pos.le]
  push_cast
  rw [div_mul_cancel₀ _ (by positivity : 2 * (l : ℝ) ≠ 0), Real.rpow_one]

end Hilbert16.CleanRoom.Route
