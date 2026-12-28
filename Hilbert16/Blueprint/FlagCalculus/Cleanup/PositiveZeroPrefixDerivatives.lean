import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.Cleanup.ZeroPrefixDerivativeIdentity
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `PositiveZeroPrefixDerivatives`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Cleanup`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- Full derivative packets chosen compatibly with the retained zero-prefix
functions. Each step is the previously specified actual derivative rule;
all steps remain positive and have full packet/coherence data.
Source: 04-calculus.tex:494–537. -/
structure PositiveZeroPrefixDerivatives (C : PacketCore Tag F n b) where
  packet : List (ComplexDerivativeSlot (n + k)) → PacketCore Tag F n b
  data : ∀ word, PacketData (packet word)
  primitive_type : ∀ word, (packet word).PrimitiveLift = C.PrimitiveLift
  primitive_lift : ∀ word t, HEq ((packet word).primitiveLift t) (C.primitiveLift t)
  empty : packet [] = C
  step : ∀ word slot,
    ∃ S : OwningDerivativeSymbols (packet word),
      ∃ I : IndependentDerivativePacket (packet word) S slot,
        packet (slot :: word) = I.core
  positive : ∀ word, (packet word).tree.array.IsPositive
  zero_prefix : ∀ word, ZeroPrefixDerivativeIdentity C (packet word) word
