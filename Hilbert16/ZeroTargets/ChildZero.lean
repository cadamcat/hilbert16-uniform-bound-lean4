import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.PrefixSupport
/-
Zero subtrees: the whole zero subtree gives every child zero subtree.

Mathematical names only. A zero subtree at the current prefix covers all
deeper leaves, hence each child's subtree is zero. This supplies the
per-child zero hypothesis of the finite-sibling pass for free.
-/
namespace Hilbert16.ZeroTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- Every child of a zero subtree has a zero subtree. -/
theorem childZero_of_subtreeZero {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {p : Fin m} {ell : Space m}
    (zero : CoupledSubtreeZero C p ell) (c : ℝ) :
    ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c) := by
  intro sign ν hmatch
  apply zero sign ν
  intro i
  have h := hmatch (Fin.castSucc i)
  simp only [PacketLabel.child, Fin.snoc_castSucc] at h
  exact h

#print axioms childZero_of_subtreeZero

end Hilbert16.ZeroTargets
