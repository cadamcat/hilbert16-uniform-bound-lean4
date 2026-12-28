import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundReachable
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTail
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.Pending.BackgroundSeriesPrefixes
import Hilbert16.OwningSymbols.Pending.PreparedPrefixAtOrBeyond
import Hilbert16.OwningSymbols.Pending.RequestUnderPrefix
import Hilbert16.OwningSymbols.Pending.RetainedDerivativeDemandLaws
import Hilbert16.OwningSymbols.Pending.SeriesRequestPrefixes
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.SymbolConversion
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Common earlier prefixes of the retained derivative coefficients

Source: 04-calculus.tex:101–127,245–268,280–304,356–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p j : Fin m} {π : Space p.val}
  {g : Bool → LiftedFunction Tag (n + k)}

/-- The selected derivative room cuts use the finite union of the prepared
original tail and the later owning-symbol operands. -/
theorem derivativeTailCoreOf_preservesZeroAtOrBeyond (T : PacketTailCore C D p π g)
    (slot : ComplexDerivativeSlot (n + k)) (σ : ∀ q : Fin m, p ≤ q → SymbolTail C D q slot)
    (root : UnderPrefix j 0 (⟨p.castSucc, π⟩ : PacketLabel m)) (earlier : j ≤ p)
    (tailPrefix : T.PreservesRequestPrefixAtOrBeyond j 0)
    (symbolsPrefix : ∀ q h, (σ q h).toPacketTailCore.PreservesRequestPrefixAtOrBeyond j 0)
    (reachable : ∀ sign, reachableRawPrefix T.atlas.tree sign (Nat.le_of_lt p.isLt) π)
    (control : DerivativeProductControl T slot (fun q h => (σ q h).toSymbol)) :
    (derivativeTailCoreOf T slot (fun q h => (σ q h).toSymbol) reachable control).PreservesRequestPrefixAtOrBeyond j 0 := by
  intro R hR input
  exact derivLeafDemand_preservesZeroAtOrBeyond T slot σ root earlier tailPrefix symbolsPrefix R hR input

/-- The selected differentiated coefficient keeps the common zero prefix
wherever its prepared items reach that band. -/
theorem derivativeCoefOf_preservesZeroAtOrBeyond (C : PacketCore Tag F n b) (D : PacketData C)
    {i j : Fin m} (hi : i.val + 1 < m) (earlier : j ≤ i) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)
    (hsource : LaterSlotSources C D i hi slot σ) (l : Fin m) (a : ℝ)
    (symbolsPrefix : ∀ q h, (σ q h slot).toPacketTailCore.PreservesRequestPrefixAtOrBeyond j 0) :
    (derivativeCoefOf C D i hi slot σ hsource l a).tail.PreservesRequestPrefixAtOrBeyond j 0 := by
  have next : j ≤ nextBand i hi := Fin.le_iff_val_le_val.mpr
    ((Fin.le_iff_val_le_val.mp earlier).trans (Nat.le_succ i.val))
  have root := TailSeries.childRoot_underZeroPrefix (hi := hi) earlier a
  exact derivativeTailCoreOf_preservesZeroAtOrBeyond (backgroundCoefOf C D i hi l a).tail slot
    (fun q h => σ q h slot) root next
    (backgroundReachableTailCoreOf_preservesRequestPrefix l _ root).atOrBeyond symbolsPrefix
    (backgroundCoefOf_spec C D i hi l a).2.1 (derivativeCoefControl C D i hi slot σ l a hsource)

#print axioms derivativeTailCoreOf_preservesZeroAtOrBeyond
#print axioms derivativeCoefOf_preservesZeroAtOrBeyond

end Hilbert16.OwningSymbols
