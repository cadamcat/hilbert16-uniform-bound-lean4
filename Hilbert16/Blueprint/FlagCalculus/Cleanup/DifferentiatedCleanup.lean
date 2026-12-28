import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.Cleanup.CleanedZeroPrefixFamily
import Hilbert16.Blueprint.FlagCalculus.Cleanup.PositiveZeroPrefixDerivatives
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `DifferentiatedCleanup`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Cleanup`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- Cleanup keeps the raw zero-prefix atlas, provides complete derivative
packets with the exact same prefix functions, and returns common finite
cleaned transition estimates. Source: 04-calculus.tex:494–558. -/
structure DifferentiatedCleanup (C : PacketCore Tag F n b) where
  derivatives : PositiveZeroPrefixDerivatives C
  plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R
  estimates : ∀ (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (plan R).working ι),
    A.Covers (plan R).comparisons →
    ∀ E : ∀ i, PacketEvaluation C (A.test i),
      ∃ response : PacketResponse A E,
        Nonempty (CleanedZeroPrefixFamily (plan R) response.family response.evaluation)
