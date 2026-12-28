import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BlockMatch
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.SegmentExtend
/-! # The shape of a replayed system

The number of stored fields can increase before a block.
The root and the dimension of the block remain unchanged.
Source: `05-elimination.tex:264–269,319–332,408–423`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Change

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m k m' k' M K n l d d' s q : ℕ} {b : Space n} {c : Space l} {v : Space q}
  {fs : ∀ i : Fin s, PacketFormula (d + i.val + 1) (n + q) m k}
  {idx : Fin q → Fin (d + s + 1)}

theorem block_cast_shape (hm : m = m') (hk : k = k') :
    ((block d b v fs idx).cast hm hk).shape = some (.block b v) := by
  subst m'
  subst k'
  rfl

theorem block_lifted (hm : m = m') (hk : k = k')
    {gs : ∀ i : Fin s, PacketFormula (d' + i.val + 1) (l + q) M K}
    {idx' : Fin q → Fin (d' + s + 1)} :
    List.Forall₂ Shape.lifted (block d' c v gs idx').shape.toList
      ((block d b v fs idx).cast hm hk).shape.toList := by
  rw [block_cast_shape]
  exact List.Forall₂.cons HEq.rfl .nil

theorem block_size :
    (block d b v fs idx).instructions.length = 1 + s + 1 := by
  simp only [instructions, Replacement.system, List.length_cons, List.length_append,
    List.length_ofFn, List.length_nil]
  omega

#print axioms block_cast_shape
#print axioms block_lifted
#print axioms block_size

end Hilbert16.CleanRoom.Change
