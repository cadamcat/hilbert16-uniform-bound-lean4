import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Held words and items

A restriction to one band prefix keeps the paid words and items at a held
join. It drops the shorter labels, so its entering prefixes are read apart.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:280–304.
-/

set_option autoImplicit false

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

/-- The words and the finite items at the held joins are paid by the same
earlier request. -/
def WordsItemsKept (R Q : PacketRequest m n k b) : Prop :=
  WordsKept R Q ∧ HeldItemsCovered R Q

end Hilbert16.OwningSymbols

/-- A paid request pays its words and items. -/
theorem Hilbert16.Blueprint.HeldDemandsKept.wordsItems {m n k : ℕ}
    {b : Hilbert16.Blueprint.Space n} {R Q : Hilbert16.Blueprint.PacketRequest m n k b}
    (kept : Hilbert16.Blueprint.HeldDemandsKept R Q) : Hilbert16.OwningSymbols.WordsItemsKept R Q :=
  ⟨kept.words, kept.items⟩
