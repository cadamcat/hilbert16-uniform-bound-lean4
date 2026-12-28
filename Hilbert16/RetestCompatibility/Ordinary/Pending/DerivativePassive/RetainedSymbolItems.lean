import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTailItems
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.TailItems
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.DependentConstruction
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedDependent
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The retained owning symbols read only items

A free node keeps the constant tail, which asks only for the request of its root; a dependent node is the chosen dependent tail,
which reads only items, and only the data before the ceiling, when the later symbols at its slot do. Descending from the last
band, every retained owning tail and every retained owning symbol reads only the items of its requests and only their data before
the ceiling.
Source: `03-separation.tex:91–112,191–204`; `04-calculus.tex:34–77,315–402`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Every retained owning tail reads only the items of its requests, and only their data before the ceiling.
Source: `04-calculus.tex:315–402`. -/
theorem retainedOwningTail_reads (C : PacketCore Tag F n b) (D : PacketData C) (j : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) :
    (retainedOwningTail C D j slot).toPacketTailCore.ReadsItems ∧
      (retainedOwningTail C D j slot).toPacketTailCore.ReadsBeforeCeiling := by
  by_cases hj : j ∈ Set.range F.freeNode
  · rw [retainedOwningTail_free C D j slot hj]
    exact ⟨fun _ _ _ _ h => agreeOnItems_tailRequested j 0 h, fun _ _ _ _ h => sameBeforeCeiling_tailRequested j 0 h⟩
  · have hi := dependent_has_next j hj
    rw [retainedOwningTail_dependent C D j slot hi hj]
    exact retainedDependent_reads C D j slot hi hj _ (retainedLaterSources C D j hi slot)
      (fun q h => retainedOwningTail_reads C D q slot)
termination_by m - j.val
decreasing_by
  have hqv := Fin.le_iff_val_le_val.mp ‹nextBand j _ ≤ q›
  change j.val + 1 ≤ q.val at hqv
  have := j.isLt
  have := q.isLt
  omega

/-- Every retained owning symbol reads only the items of its requests. Source: `04-calculus.tex:315–402`. -/
theorem retainedSymbols_readsItems (C : PacketCore Tag F n b) (D : PacketData C) (j : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) : (retainedSymbols C D j slot).ReadsItems :=
  SymbolTail.toSymbol_readsItems (retainedOwningTail_reads C D j slot).1

/-- Every retained owning symbol reads only the data of its requests fixed before the ceiling.
Source: `04-calculus.tex:315–402,417–429`. -/
theorem retainedSymbols_readsBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C) (j : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) : (retainedSymbols C D j slot).ReadsBeforeCeiling :=
  SymbolTail.toSymbol_readsBeforeCeiling (retainedOwningTail_reads C D j slot).2

/-- Every retained owning tail names only the domains of its requests. Source: `04-calculus.tex:315–402`. -/
theorem retainedOwningTail_keepsNamed (C : PacketCore Tag F n b) (D : PacketData C) (j : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) : (retainedOwningTail C D j slot).toPacketTailCore.KeepsNamed := by
  by_cases hj : j ∈ Set.range F.freeNode
  · rw [retainedOwningTail_free C D j slot hj]
    exact fun _ _ => namedWithin_tailRequested j 0
  · have hi := dependent_has_next j hj
    rw [retainedOwningTail_dependent C D j slot hi hj]
    exact retainedDependent_keepsNamed C D j slot hi hj _ (retainedLaterSources C D j hi slot)
      (fun q h => retainedOwningTail_keepsNamed C D q slot)
termination_by m - j.val
decreasing_by
  have hqv := Fin.le_iff_val_le_val.mp ‹nextBand j _ ≤ q›
  change j.val + 1 ≤ q.val at hqv
  have := j.isLt
  have := q.isLt
  omega

/-- Every retained owning symbol names only the domains of its requests. Source: `04-calculus.tex:315–402`. -/
theorem retainedSymbols_keepsNamed (C : PacketCore Tag F n b) (D : PacketData C) (j : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) : (retainedSymbols C D j slot).KeepsNamed :=
  SymbolTail.toSymbol_keepsNamed (retainedOwningTail_keepsNamed C D j slot)

#print axioms retainedSymbols_readsItems
#print axioms retainedSymbols_readsBeforeCeiling
#print axioms retainedSymbols_keepsNamed

end Hilbert16.RetestCompatibility.DerivativePassive
