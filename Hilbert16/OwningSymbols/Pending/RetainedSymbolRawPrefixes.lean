import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.FreeAtlas
import Hilbert16.OwningSymbols.Pending.BandGraftPrefixChildren
import Hilbert16.OwningSymbols.Pending.FreeSymbolAtlas
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.DependentConstruction
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.GraftedBand
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedDependent
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolSeries
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.SeriesBand
/-! # Raw prefixes before the owning band of a retained symbol

Source: 04-calculus.tex:245–268,315–354,356–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Tag F n b) (D : PacketData C)

/-- Before its owning band, the retained symbol can only take the zero
child on a raw branch. This is a property of the selected atlas. -/
theorem retainedOwningTail_children_zero_before (p i : Fin m) (before : i < p)
    (slot : ComplexDerivativeSlot (n + k)) (sign : Bool) (x : Space i.val) :
    (retainedOwningTail C D p slot).atlas.tree.children sign i x ⊆ ({0} : Set ℝ) := by
  classical
  by_cases free : p ∈ Set.range F.freeNode
  · rw [retainedOwningTail_free C D p slot free]
    let A := (freeSymbolAtlas_exists C p slot free.choose free.choose_spec).some
    change A.atlas.tree.children sign i x ⊆ _
    rw [A.children sign i x] <;> exact Set.Subset.rfl
  · have step := dependent_has_next p free
    let later := fun q (_ : nextBand p step ≤ q) s => retainedOwningTail C D q s
    let sources := retainedLaterSources C D p step slot
    let BD := seriesBandData (symbolBandData C D p step slot later sources)
      (retainedSymbolSeries C D p step slot later sources)
    rw [retainedOwningTail_dependent C D p slot step free,
      retainedDependent_atlas C D p slot step free later sources]
    exact graftBand_children_subset_prefix BD sign x (Fin.lt_def.mp before)

#print axioms retainedOwningTail_children_zero_before

end Hilbert16.RetestCompatibility.DerivativePassive
