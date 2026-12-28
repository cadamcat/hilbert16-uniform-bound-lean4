import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTailSide
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.TailSideAlgebra
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.DependentConstruction
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedDependent
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolItems
/-! # The retained owning symbols have side needs before the ceiling

A free node needs no side weight; a dependent node is the chosen dependent tail, which has a side need before the ceiling when the
later symbols at its slot do. Descending from the last band, every retained owning symbol has a side need which reads only the
data of its request fixed before the ceiling of the angles, so the side weight which pays it can be fixed before the angles.
Source: `03-separation.tex:91–112,191–204`; `04-calculus.tex:315–402,407–429,458–481`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Every retained owning tail has a side need before the ceiling. Source: `04-calculus.tex:315–402,407–429`. -/
theorem retainedOwningTail_sideBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C) (j : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) : (retainedOwningTail C D j slot).toPacketTailCore.SideBeforeCeiling := by
  by_cases hj : j ∈ Set.range F.freeNode
  · rw [retainedOwningTail_free C D j slot hj]
    exact fun _ _ _ _ => rfl
  · have hi := dependent_has_next j hj
    rw [retainedOwningTail_dependent C D j slot hi hj]
    exact retainedDependent_sideBeforeCeiling C D j slot hi hj _ (retainedLaterSources C D j hi slot)
      (fun q h => retainedOwningTail_sideBeforeCeiling C D q slot)
termination_by m - j.val
decreasing_by
  have hqv := Fin.le_iff_val_le_val.mp ‹nextBand j _ ≤ q›
  change j.val + 1 ≤ q.val at hqv
  have := j.isLt
  have := q.isLt
  omega

/-- Every retained owning symbol has a side need which reads only the data of its request fixed before the ceiling.
Source: `04-calculus.tex:315–402,407–429,458–481`. -/
theorem retainedSymbols_sideBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C) (j : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) : (retainedSymbols C D j slot).SideBeforeCeiling :=
  SymbolTail.toSymbol_sideBeforeCeiling (retainedOwningTail_sideBeforeCeiling C D j slot)

#print axioms retainedSymbols_sideBeforeCeiling

end Hilbert16.RetestCompatibility.DerivativePassive
