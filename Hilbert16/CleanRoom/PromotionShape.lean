import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PromotionPadding
import Hilbert16.CleanRoom.PromotionPlacement
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.WidthPositions
/-! # The shape of a paired promotion

Casting back to the initial flag changes none of the
indices of the residual or the stored width. The affine
log remainder and the selected sign are preserved.
Source: `05-elimination.tex:103–115,138–155,254–269,305–314`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m k n m' k' l M K d d' : ℕ}

theorem Change.cast_promotion_shape (hm : m' = M) (hk : k' = K)
    (b : Space l) (q : Promotion l m' k') (g : PacketFormula d' (l + 1) m' k')
    (a : Space n) (p : Promotion n m k) (v : Option (PacketFormula d (n + 1) m k))
    (fk : k = k') (same : HEq q.exponent p.exponent) (keep : p.retains q (Fin.cast fk)) :
    let target := (Change.promotion d' b q (some g)).cast hm hk
    target.shape.isSome ∧
    List.Forall₂ Shape.lifted (Change.promotion d a p v).shape.toList target.shape.toList ∧
    target.instructions.head? = some (.absorb (q.width.corrected (some g)).formula) ∧
    ¬ target.Structural := by
  subst M K
  exact ⟨rfl, .cons ⟨same.symm, fk, keep⟩ .nil, rfl, fun h => h⟩

#print axioms Change.cast_promotion_shape

end Hilbert16.CleanRoom
