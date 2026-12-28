import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeItems
import Hilbert16.CleanRoom.Calculus.DerivativeKeptColumns
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.IndependentDerivatives.RetainedTailHeld
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTailItems
import Hilbert16.OwningSymbols.TailItems
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolItems
/-! # The retained owning symbols read only items

The retained owning symbols read only the items of their requests and agree before the ceiling, so the derivative construction
with the retained symbols has the column growth with symbols without further premises.
Source: `03-separation.tex:91–112,149–172,1107–1116`; `04-calculus.tex:34–77,95–127,315–402`. -/

set_option autoImplicit false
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

/-- The derivative construction with the retained owning symbols has the column growth with symbols.
Source: `03-separation.tex:91–112,149–172`; `04-calculus.tex:95–127,315–402`. -/
theorem derivativeColumnGrowthWithSymbols_retained (C : PacketCore Tag F n b) (D : PacketData C) (hm : 0 < m)
    (slot : ComplexDerivativeSlot (n + k)) : DerivativeColumnGrowthWithSymbols C slot :=
  derivativeColumnGrowthWithSymbols C D hm (retainedSymbols C D) slot (fun q => retainedSymbols_sources C D q slot)
    (retainedSymbols_derivativeTailHeld C D slot) (fun q => retainedSymbols_itemsRead C D q slot) (fun q => retainedSymbols_ceilingRead C D q slot)

#print axioms retainedSymbols_itemsRead
#print axioms retainedSymbols_ceilingRead
#print axioms derivativeColumnGrowthWithSymbols_retained

end Hilbert16.CleanRoom.JointGrowth
