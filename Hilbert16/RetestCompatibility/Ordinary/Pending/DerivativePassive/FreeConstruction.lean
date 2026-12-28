import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.FreeTail
import Hilbert16.IndependentDerivatives.SourceControls.FreeTailTransport
import Hilbert16.OwningSymbols.FreeAtlas
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.FreeBounds
/-! # Free-node derivative symbols with a retained atlas -/

noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive.FreeSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols
open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem tail_with_atlas (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (slot : ComplexDerivativeSlot (n + k)) (l : Fin k) (hl : F.freeNode l = i)
    (V : FreeSymbolAtlas C i slot (freeSymbolValue slot l)) :
    ∃ T : SymbolTail C D i slot, T.atlas = V.atlas :=
  ⟨Hilbert16.IndependentDerivatives.freeSymbolTailOfAtlas C D i slot l hl V, rfl⟩

end Hilbert16.RetestCompatibility.DerivativePassive.FreeSymbols
