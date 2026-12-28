import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CoupledFamilyAssembly
import Hilbert16.Separation.Pending.CoupledFamilyConstants
/-!
# The coupled family of finitely many packets

Finitely many coupled packets on the threshold of the bounds form a coupled
family with the common constants chosen by `exists_coupled_family_constants`.
Source: 03-separation.tex:174–205, 270–294.
-/

noncomputable section

namespace Hilbert16.Separation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The coupled family of the given packets with chosen common constants. -/
def familyOfPackets [Finite ι] (B : DifferentiatedPacketBounds A E)
    (packet : ∀ i sign, CoupledPacket (E i) sign p ell B.threshold) : CoupledFamily A E p ell :=
  let h := exists_coupled_family_constants packet
  coupledFamilyOfPackets B packet (Classical.choose h) (Classical.choose (Classical.choose_spec h))
    (Classical.choose (Classical.choose_spec (Classical.choose_spec h)))
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).1
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).2.1
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).2.2.1
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).2.2.2.1
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).2.2.2.2.1
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).2.2.2.2.2.1
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).2.2.2.2.2.2.1
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).2.2.2.2.2.2.2

/-- The family's bounds and packets are the given ones. -/
theorem familyOfPackets_packet [Finite ι] (B : DifferentiatedPacketBounds A E)
    (packet : ∀ i sign, CoupledPacket (E i) sign p ell B.threshold) (i : ι) (sign : Bool) :
    (familyOfPackets B packet).packet i sign = packet i sign := rfl

end Hilbert16.Separation
