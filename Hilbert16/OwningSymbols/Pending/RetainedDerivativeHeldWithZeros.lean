import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTail
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.Pending.BandTailHeldWithZeros
import Hilbert16.OwningSymbols.Pending.PreparedPrefixAtOrBeyond
import Hilbert16.OwningSymbols.Pending.PreparedRootPaddingTransfer
import Hilbert16.OwningSymbols.Pending.RetainedDerivativeDemandLaws
import Hilbert16.OwningSymbols.SymbolConversion
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.PacketCalculus.RawPrefixFibers
/-! # Held demands of a derivative tail

Source: 04-calculus.tex:101–127,245–268,280–304,356–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
  {g : Bool → LiftedFunction Tag (n + k)}

/-- The actual derivative demand keeps the held requests and entering
prefixes of the prepared tail and each owning symbol. -/
theorem derivativeTailCoreOf_heldWithZeros (T : PacketTailCore C D p π g)
    (slot : ComplexDerivativeSlot (n + k)) (symbols : ∀ q : Fin m, p ≤ q → SymbolTail C D q slot)
    (tail : T.HeldWithZeros)
    (held : ∀ q h, (symbols q h).toPacketTailCore.HeldWithZeros)
    (padded : ∀ q h, (symbols q h).toPacketTailCore.RootPaddingItems)
    (preserves : ∀ q h a, a ≤ q → (symbols q h).toPacketTailCore.PreservesRequestPrefixAtOrBeyond a 0)
    (zero : ∀ q (h : p ≤ q) sign (i : Fin m), i < q → ∀ x : Space i.val,
      (symbols q h).atlas.tree.children sign i x ⊆ ({0} : Set ℝ))
    (reachable : ∀ sign, reachableRawPrefix T.atlas.tree sign (Nat.le_of_lt p.isLt) π)
    (control : DerivativeProductControl T slot (fun q h => (symbols q h).toSymbol)) :
    (derivativeTailCoreOf T slot (fun q h => (symbols q h).toSymbol) reachable control).HeldWithZeros :=
  PacketTailCore.heldWithZeros_of_derivLeafDemand T slot symbols _ (fun _ _ => rfl)
    tail held padded preserves zero

#print axioms derivativeTailCoreOf_heldWithZeros

end Hilbert16.OwningSymbols
