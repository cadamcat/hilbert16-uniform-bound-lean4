import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Affine.Output
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Affine.Tests
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.GeneratedEvaluations
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.SourceTaylor
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Data
import Hilbert16.OrdinaryPacketPackages.Affine.DatumSource
import Hilbert16.OrdinaryPacketPackages.Affine.Push
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
/-! # Input estimates on the actual source of an affine evaluation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b c : Space n}
  {L : Space n ≃L[ℝ] Space n} {P : AffineDatumSource Tag F n b}
  {evRooms : DatumEvaluationRooms P.core P.data} {R : PacketRequest m n k c} {ι : Type}
  {out : ControlledPacketTests F c ((pullDatum b c L P).plan R).working ι}
  {E : ∀ i, PacketEvaluation (affineCore b c L P.core) (out.test i)}

/-- The transported datum asks the source room predicate of the pushed
tests. For a retained affine source, pushing its pulled tests recovers those
same complete source tests, including the total real references.
Source: 04-calculus.tex:34–62,185–241. -/
theorem AffineRetainedEvaluation.source_rooms (ret : AffineRetainedEvaluation L P evRooms R ι out E)
    (W : SupplyRooms P.core P.data)
    (hrooms : (AffineSupply.affineRooms c L P W).holds R _ out.test) :
    W.holds (pushRequest b c L R) _ ret.family.test := by
  rw [ret.output_family] at hrooms
  refine W.holds_of_eq (R := pushRequest b c L R)
    (T := fun i => pushPacketTest b c L (pullPacketTest b c L (ret.family.test i))) hrooms ?_
  exact fun i => (AffineSupply.pushPacketTest_pullPacketTest (c := c) L (ret.family.test i)).symm

/-- Affine transport copies the comparison list and the family's threshold,
so coverage is coverage by the actual retained source family.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–62,185–241. -/
theorem AffineRetainedEvaluation.source_covers (ret : AffineRetainedEvaluation L P evRooms R ι out E)
    (hcov : out.Covers ((pullDatum b c L P).plan R).comparisons) :
    ret.family.Covers (P.data.plan (pushRequest b c L R)).comparisons := by
  rw [ret.output_family] at hcov
  exact hcov

/-- Recover the common finite Taylor bounds on the same full source family
that supplies the retained evaluations, at the original order and backstep.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–62,185–241. -/
def AffineRetainedEvaluation.sourceTaylorControl (ret : AffineRetainedEvaluation L P evRooms R ι out E)
    (M : ℕ) (H : OrdinaryTaylorControl out M) : OrdinaryTaylorControl ret.family M := by
  rw [ret.output_family] at H
  exact affineSourceTaylorControl L ret.family P.core.firstBand P.core.firstBand_zero M H

end Hilbert16.InversePackets.DatumEstimates
