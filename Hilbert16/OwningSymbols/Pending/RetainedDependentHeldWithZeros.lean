import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.SymbolBandRoot
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.Pending.BandTailHeldWithZeros
import Hilbert16.OwningSymbols.Pending.PreparedPrefixAtOrBeyond
import Hilbert16.OwningSymbols.Pending.RequestUnderPrefix
import Hilbert16.OwningSymbols.Pending.SeriesPrefixAtOrBeyond
import Hilbert16.OwningSymbols.Pending.SymbolRootOwnedEntries
import Hilbert16.OwningSymbols.Pending.SymbolRootRequestPrefix
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailItems
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.TailSideAlgebra
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.GraftedBand
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedDependent
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolSeries
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.SeriesBand
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.SeriesFunctions
/-! # Held demands of the selected dependent owning symbol

Source: 03-separation.tex:132–147 and 04-calculus.tex:141–158,280–304,356–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The literal graft of a dependent symbol inherits held demands from
the coefficient preparations of its selected series. The two signed zero
roots of the symbol pay their common prefix through the parent band. -/
theorem retainedDependent_heldWithZeros (C : PacketCore Tag F n b)
    (D : PacketData C) (i : Fin m) (slot : ComplexDerivativeSlot (n + k))
    (hi : i.val + 1 < m) (dep : i ∉ Set.range F.freeNode)
    (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)
    (hsource : LaterSlotSources C D i hi slot σ)
    (within : (retainedSymbolSeries C D i hi slot σ hsource).PreservesZeroRequestPrefixAtOrBeyond i)
    (children : ∀ a, ((retainedSymbolSeries C D i hi slot σ hsource).coef a).tail.HeldWithZeros) :
    (retainedDependent C D i slot hi dep σ hsource).toPacketTailCore.HeldWithZeros := by
  have tail := (retainedDependent_with_sources_items C D i slot hi dep σ hsource).choose_spec.2.2.2
  change (retainedDependent C D i slot hi dep σ hsource).toPacketTailCore = _ at tail
  rw [tail]
  exact bandTailCoreOf_heldWithZeros_of_symbolDemand _ _
    (BandParentEntries.of_childPreservationAtOrBeyond _ within) (fun _ _ => rfl) children

/-- At every earlier band the selected dependent tail retains the common
zero prefix of the root and all its coefficient demands. -/
theorem retainedDependent_preservesZeroAtOrBeyond (C : PacketCore Tag F n b)
    (D : PacketData C) {i j : Fin m} (earlier : j ≤ i) (slot : ComplexDerivativeSlot (n + k))
    (hi : i.val + 1 < m) (dep : i ∉ Set.range F.freeNode)
    (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)
    (hsource : LaterSlotSources C D i hi slot σ)
    (within : (retainedSymbolSeries C D i hi slot σ hsource).PreservesZeroRequestPrefixAtOrBeyond j) :
    (retainedDependent C D i slot hi dep σ hsource).toPacketTailCore.PreservesRequestPrefixAtOrBeyond j 0 := by
  have tail := (retainedDependent_with_sources_items C D i slot hi dep σ hsource).choose_spec.2.2.2
  change (retainedDependent C D i slot hi dep σ hsource).toPacketTailCore = _ at tail
  rw [tail]
  intro R hR input
  have root : UnderPrefix j 0 (⟨i.castSucc, 0⟩ : PacketLabel m) :=
    ⟨Fin.le_iff_val_le_val.mp earlier, fun _ => rfl⟩
  refine bandDemand_underPrefixAtOrBeyond _ _ root ?_ R hR input ?_
  · intro a
    exact within a
  · exact (symbolDemand_underZeroPrefix C hi earlier input).atOrBeyond

#print axioms retainedDependent_heldWithZeros
#print axioms retainedDependent_preservesZeroAtOrBeyond

end Hilbert16.RetestCompatibility.DerivativePassive
