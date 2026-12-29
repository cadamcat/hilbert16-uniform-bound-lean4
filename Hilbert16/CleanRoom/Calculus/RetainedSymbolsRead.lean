import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.CleanRoom.Calculus.DerivativeKept
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolItems
/-! # The retained owning symbols read only items

The retained owning symbols read only the items of their requests and agree before the ceiling, so the derivative construction
with the retained symbols has the column growth with symbols without further premises.
Source: `03-separation.tex:91–112,149–172,1107–1116`; `04-calculus.tex:34–77,95–127,315–402`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus
open Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem symbolItemsRead_of_readsItems {C : PacketCore Tag F n b} {i : Fin m} {slot : ComplexDerivativeSlot (n + k)}
    {s : OwningDerivativeSymbol C i slot} (h : s.ReadsItems) : SymbolItemsRead s :=
  fun R R' hR hR' e => sameItems_iff_agreeOnItems.mpr (h R R' hR hR' (sameItems_iff_agreeOnItems.mp e))

theorem symbolCeilingRead_of_readsBeforeCeiling {C : PacketCore Tag F n b} {i : Fin m} {slot : ComplexDerivativeSlot (n + k)}
    {s : OwningDerivativeSymbol C i slot} (h : s.ReadsBeforeCeiling) : SymbolCeilingRead s :=
  h

/-- The retained owning symbols read only the items of their requests. -/
theorem retainedSymbols_itemsRead (C : PacketCore Tag F n b) (D : PacketData C) (q : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) : SymbolItemsRead (retainedSymbols C D q slot) :=
  symbolItemsRead_of_readsItems (retainedSymbols_readsItems C D q slot)

/-- The retained owning symbols agree before the ceiling. -/
theorem retainedSymbols_ceilingRead (C : PacketCore Tag F n b) (D : PacketData C) (q : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) : SymbolCeilingRead (retainedSymbols C D q slot) :=
  symbolCeilingRead_of_readsBeforeCeiling (retainedSymbols_readsBeforeCeiling C D q slot)

end Hilbert16.CleanRoom.JointGrowth
