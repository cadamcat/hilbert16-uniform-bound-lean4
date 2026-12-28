import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# A coupled family from its packets

Coupled packets of the members of a controlled family on one threshold, with
common source and join constants, form a coupled family.
Source: 03-separation.tex:174–205, 270–294.
-/

noncomputable section

namespace Hilbert16.Separation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The coupled family with the given packets and common constants. -/
def coupledFamilyOfPackets (B : DifferentiatedPacketBounds A E)
    (packet : ∀ i sign, CoupledPacket (E i) sign p ell B.threshold)
    (sourceCount : ℕ) (sourcePrecision commonBound : ℝ) (hprecision : 0 < sourcePrecision)
    (hbound : 0 < commonBound)
    (hcount : ∀ i sign, (packet i sign).sourceCount ≤ sourceCount)
    (hsourcePrecision : ∀ i sign q, sourcePrecision ≤ ((packet i sign).source q).precision)
    (hprefactor : ∀ i sign q, ((packet i sign).source q).prefactor ≤ commonBound)
    (hcost : ∀ i sign q, sourcePrecision ≤ ((packet i sign).source q).costLower)
    (hjoinPrecision : ∀ i sign, sourcePrecision ≤ (packet i sign).joinPrecision)
    (hjoinConstant : ∀ i sign, (packet i sign).joinConstant ≤ commonBound) :
    CoupledFamily A E p ell where
  bounds := B
  packet := packet
  sourceCount := sourceCount
  sourcePrecision := sourcePrecision
  sourcePrecision_positive := hprecision
  commonBound := commonBound
  commonBound_positive := hbound
  source_count := hcount
  source_precision := hsourcePrecision
  source_prefactor := hprefactor
  source_cost := hcost
  join_precision := hjoinPrecision
  join_constant := hjoinConstant

end Hilbert16.Separation
