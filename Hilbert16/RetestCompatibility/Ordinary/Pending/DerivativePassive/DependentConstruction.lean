import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesGeometric
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.BandSourceFactors
import Hilbert16.IndependentDerivatives.SourceControls.SymbolBandRoot
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.FreeArrays
import Hilbert16.OwningSymbols.Pending.BandNonneg
/-! # Dependent owning tails with their coefficient recursion -/

noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A dependent node has a band after its owning band. -/
theorem dependent_has_next (j : Fin m) (hj : j ∉ Set.range F.freeNode) :
    j.val + 1 < m := by
  obtain ⟨q, hjq, _, _⟩ := F.leading j hj
  have hlt := Fin.lt_iff_val_lt_val.mp hjq
  have := q.isLt
  omega

/-- Retain the supplied atlas and the actual free-node tail construction.
Source: 04-calculus.tex:101–127,356–363,407–415. -/
def selectedFreeTail (C : PacketCore Tag F n b) (D : PacketData C)
    (j : Fin m) (slot : ComplexDerivativeSlot (n + k))
    (hj : j ∈ Set.range F.freeNode) : SymbolTail C D j slot :=
  Hilbert16.IndependentDerivatives.freeSymbolTailOfAtlas C D j slot hj.choose hj.choose_spec
    (freeSymbolAtlas_exists C j slot hj.choose hj.choose_spec).some

end Hilbert16.RetestCompatibility.DerivativePassive
