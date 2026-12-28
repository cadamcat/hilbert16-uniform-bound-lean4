import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundReachable
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Pending.BandTailHeldWithZeros
import Hilbert16.OwningSymbols.Pending.HeldRequestLeafLaws
import Hilbert16.OwningSymbols.Pending.PreparedPrefixAtOrBeyond
import Hilbert16.OwningSymbols.Pending.PreparedRootPaddingTransfer
import Hilbert16.OwningSymbols.Pending.RetainedDerivativeHeldWithZeros
import Hilbert16.OwningSymbols.Pending.TailHeldWithZerosAdapters
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Held demands of a differentiated background coefficient

Source: 04-calculus.tex:141–158,351–402,407–429.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The actual differentiated background coefficient inherits both held
preparation laws from its reachable tail and selected later symbols. -/
theorem derivativeCoefOf_heldWithZeros (C : PacketCore Tag F n b) (D : PacketData C)
    {i : Fin m} (hi : i.val + 1 < m) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)
    (sources : LaterSlotSources C D i hi slot σ) (l : Fin m) (a : ℝ)
    (held : ∀ q h, (σ q h slot).toPacketTailCore.HeldWithZeros)
    (padded : ∀ q h, (σ q h slot).toPacketTailCore.RootPaddingItems)
    (preserves : ∀ q h a, a ≤ q → (σ q h slot).toPacketTailCore.PreservesRequestPrefixAtOrBeyond a 0)
    (zero : ∀ q h sign (a : Fin m), a < q → ∀ x : Space a.val,
      (σ q h slot).atlas.tree.children sign a x ⊆ ({0} : Set ℝ)) :
    (derivativeCoefOf C D i hi slot σ sources l a).tail.HeldWithZeros := by
  have base : (backgroundCoefOf C D i hi l a).tail.HeldWithZeros :=
    (backgroundReachableTailCoreOf_heldRequestLaws l).withFixedZeros
  exact derivativeTailCoreOf_heldWithZeros (backgroundCoefOf C D i hi l a).tail slot
    (fun q h => σ q h slot) base held padded preserves zero
    (backgroundCoefOf_spec C D i hi l a).2.1 (derivativeCoefControl C D i hi slot σ l a sources)

#print axioms derivativeCoefOf_heldWithZeros

end Hilbert16.OwningSymbols
