import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Basic
import Hilbert16.IndependentDerivatives.Pending.PacketTail
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTail
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.Pending.BandTailHeldWithZeros
import Hilbert16.OwningSymbols.Pending.CoefficientHeldPreparation
import Hilbert16.OwningSymbols.Pending.PreparedPrefixAtOrBeyond
import Hilbert16.OwningSymbols.Pending.RetainedDerivativeHeldWithZeros
import Hilbert16.OwningSymbols.Pending.RetainedOwningHeldWithZeros
import Hilbert16.OwningSymbols.Pending.RetainedOwningRootPadding
import Hilbert16.OwningSymbols.Pending.RetainedSymbolRawPrefixes
import Hilbert16.OwningSymbols.Pending.TailHeldWithZerosAdapters
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # Held demands of a derivative with the retained owning symbols

Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:245–313,356–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Tag F n b) (D : PacketData C) (hm : 0 < m)

/-- The packet's own root demand adds its two fixed roots to the request. -/
theorem packetTailCoreOfBase_heldWithZeros : (packetTailCoreOfBase C D hm).HeldWithZeros :=
  (PacketTailCore.heldRequestLaws_of_tailRequested (packetTailCoreOfBase C D hm)
    (fun _ _ => rfl)).withFixedZeros

/-- The derivative tail inherits the held laws of the original packet
and its selected owning symbols. -/
theorem retainedDerivativeTail_heldWithZeros (slot : ComplexDerivativeSlot (n + k))
    (reachable : ∀ sign, reachableRawPrefix (packetTailCoreOfBase C D hm).atlas.tree sign
      (Nat.le_of_lt (⟨0, hm⟩ : Fin m).isLt) (0 : Space 0))
    (control : DerivativeProductControl (packetTailCoreOfBase C D hm) slot
      (fun q _ => retainedSymbols C D q slot)) :
    (derivativeTailCoreOf (packetTailCoreOfBase C D hm) slot
      (fun q _ => retainedSymbols C D q slot) reachable control).HeldWithZeros :=
  derivativeTailCoreOf_heldWithZeros (packetTailCoreOfBase C D hm) slot
    (fun q _ => retainedOwningTail C D q slot) (packetTailCoreOfBase_heldWithZeros C D hm)
    (fun q _ => (retainedOwningTail_receipts C D q slot).1)
    (fun q _ => retainedOwningTail_rootPaddingItems C D q slot)
    (fun q _ => (retainedOwningTail_receipts C D q slot).2)
    (fun q _ sign i hi x => retainedOwningTail_children_zero_before C D q i hi slot sign x)
    reachable control

#print axioms packetTailCoreOfBase_heldWithZeros
#print axioms retainedDerivativeTail_heldWithZeros

end Hilbert16.RetestCompatibility.DerivativePassive
