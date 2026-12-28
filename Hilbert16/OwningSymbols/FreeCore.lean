import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.FreeAtlas
import Hilbert16.OwningSymbols.Pending.FreeSymbolAtlas
import Hilbert16.OwningSymbols.Pending.FreeTailCore
import Hilbert16.OwningSymbols.Tails
/-!
# Free-node owning symbols

At a free node the current scale is an independent coordinate, so its owning
derivative is a constant and the tail tree has the single exponent zero.
Source: 04-calculus.tex:356–363.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Free-node symbols have tails. Source: 04-calculus.tex:356–363. -/
theorem symbolTail_free (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) (hfree : i ∈ Set.range F.freeNode) :
    Nonempty (SymbolTail C D i slot) := by
  obtain ⟨l, hl⟩ := hfree
  obtain ⟨V⟩ := freeSymbolAtlas_exists C i slot l hl
  exact symbolTail_free_of_atlas C D i slot l hl V

end Hilbert16.OwningSymbols
