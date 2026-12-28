import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Coupled families with their supplied common constants

A common finite source budget and common positive source and join bounds
assemble a native family while retaining every packet on its actual test.
Source: 03-separation.tex:174–205,270–294,379–411.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- Retain the supplied packets, threshold and common numerical bounds. -/
def familyOfUniformPackets (B : DifferentiatedPacketBounds A E)
    (packet : ∀ i sign, CoupledPacket (E i) sign p ell B.threshold)
    (N : ℕ) (c K : ℝ) (hc : 0 < c) (hK : 0 < K)
    (hcount : ∀ i sign, (packet i sign).sourceCount ≤ N)
    (hsource : ∀ i sign q, c ≤ ((packet i sign).source q).precision ∧
      ((packet i sign).source q).prefactor ≤ K ∧ c ≤ ((packet i sign).source q).costLower)
    (hjoinPrecision : ∀ i sign, c ≤ (packet i sign).joinPrecision)
    (hjoinConstant : ∀ i sign, (packet i sign).joinConstant ≤ K) : CoupledFamily A E p ell where
  bounds := B
  packet := packet
  sourceCount := N
  sourcePrecision := c
  sourcePrecision_positive := hc
  commonBound := K
  commonBound_positive := hK
  source_count := hcount
  source_precision := fun i sign q => (hsource i sign q).1
  source_prefactor := fun i sign q => (hsource i sign q).2.1
  source_cost := fun i sign q => (hsource i sign q).2.2
  join_precision := hjoinPrecision
  join_constant := hjoinConstant

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
