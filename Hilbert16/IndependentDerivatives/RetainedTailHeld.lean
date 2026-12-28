import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Basic
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.Pending.PacketTail
import Hilbert16.IndependentDerivatives.Pending.RetainedDerivativeTailHeld
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The retained owning symbols pay the held derivative tail

Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:245–313,356–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The derivative tail of a packet with its retained owning symbols keeps
the held demands at every slot. -/
theorem retainedSymbols_derivativeTailHeld (C : PacketCore Tag F n b) (D : PacketData C)
    (slot : ComplexDerivativeSlot (n + k)) : DerivativeTailHeld D (retainedSymbols C D) slot :=
  fun hm reachable control => retainedDerivativeTail_heldWithZeros C D hm slot reachable control

#print axioms retainedSymbols_derivativeTailHeld

end Hilbert16.IndependentDerivatives
