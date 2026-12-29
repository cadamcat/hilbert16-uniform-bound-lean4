import Hilbert16.CleanRoom.Calculus.BoundedWordStrips
import Hilbert16.CleanRoom.Calculus.PositiveWordRepresentatives
import Hilbert16.CleanRoom.Calculus.PositiveZeroCoefficients
import Hilbert16.CleanRoom.Calculus.PositiveNegativeRate
/-! # Angular replies on one controlled family with bounded forward jets -/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The selected reply on one family with bounded forward jets and small jets on fixed windows
about its original anchors. The estimates are read at their stated lead.
Source: `04-calculus.tex:46–77,197–205,494–605`. -/
abbrev PositiveAngularRepliesBounded (D : PacketData C) (continuation : RoomComplexPathSupply C D)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  PositiveAngularRepliesAfterAtUsing .bounded (CertifiedBoundedThrough D mark) (ZeroPrefixPruned C) D continuation mark

end Hilbert16.CleanRoom
