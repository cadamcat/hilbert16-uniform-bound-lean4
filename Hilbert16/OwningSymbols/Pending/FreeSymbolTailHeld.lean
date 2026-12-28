import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.FreeTail
import Hilbert16.OwningSymbols.FreeAtlas
import Hilbert16.OwningSymbols.Pending.BandTailHeldWithZeros
import Hilbert16.OwningSymbols.Pending.CoefficientHeldPreparation
import Hilbert16.OwningSymbols.Pending.TailHeldWithZerosAdapters
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
/-! # Held preparation of a free owning symbol

Source: 04-calculus.tex:101–127,356–363.
-/

set_option autoImplicit false

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem freeSymbolTailOfAtlas_heldWithZeros (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (slot : ComplexDerivativeSlot (n + k)) (l : Fin k) (located : F.freeNode l = p)
    (V : FreeSymbolAtlas C p slot (freeSymbolValue slot l)) :
    (freeSymbolTailOfAtlas C D p slot l located V).toPacketTailCore.HeldWithZeros :=
  (PacketTailCore.heldRequestLaws_of_tailRequested _ (fun _ _ => rfl)).withFixedZeros

#print axioms freeSymbolTailOfAtlas_heldWithZeros

end Hilbert16.IndependentDerivatives
