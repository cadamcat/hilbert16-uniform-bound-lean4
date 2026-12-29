import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
/-
Zero root targets and zero subtrees: basic setup.

Mathematical names only. This module records the two owned package types
and proves a trivial re-export helper with only the allowed axioms.
-/
namespace Hilbert16.ZeroTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- The first band precedes every level. -/
theorem firstBand_le_any {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (p : Fin m) :
    C.firstBand ≤ p := by
  rw [Fin.le_def, C.firstBand_zero]
  exact Nat.zero_le _

end Hilbert16.ZeroTargets
