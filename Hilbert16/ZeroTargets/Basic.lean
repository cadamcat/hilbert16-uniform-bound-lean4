import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.PrefixSupport
/-
Zero root targets and zero subtrees: basic setup.

Mathematical names only. This module records the two owned package types
and proves a trivial re-export helper with only the allowed axioms.
-/
namespace Hilbert16.ZeroTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- The zero-tree array gives the root coupled subtree zero. -/
theorem root_subtree_zero_of_isZero {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : Blueprint.PacketCore Tag F n b} (zero : C.tree.array.IsZero) :
    Blueprint.CoupledSubtreeZero C C.firstBand 0 := by
  intro sign ν _
  exact zero sign ν

#print axioms root_subtree_zero_of_isZero

/-- The first band precedes every level. -/
theorem firstBand_le_any {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (p : Fin m) :
    C.firstBand ≤ p := by
  rw [Fin.le_def, C.firstBand_zero]
  exact Nat.zero_le _

#print axioms firstBand_le_any

end Hilbert16.ZeroTargets
