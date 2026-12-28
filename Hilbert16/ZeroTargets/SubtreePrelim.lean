import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
/-
Zero subtrees: child-to-prefix transport.

Mathematical names only. The downward induction passes a zero child
at the current level to the coupled-subtree hypothesis at the next
prefix; the labels agree by the prefix-coefficient identity.
-/
namespace Hilbert16.ZeroTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- A zero child gives the zero-subtree hypothesis at the next prefix. -/
theorem coupledSubtreeZero_of_child_zero {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {p : Fin m} {ell : Space m} {a : ℝ}
    {hp : p.val + 1 < m}
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) a)) :
    CoupledSubtreeZero C ⟨p.val + 1, hp⟩ (Function.update ell p a) := by
  unfold CoupledSubtreeZero
  rw [← child_label_next_prefix p ell a hp]
  exact zero

#print axioms coupledSubtreeZero_of_child_zero

end Hilbert16.ZeroTargets
