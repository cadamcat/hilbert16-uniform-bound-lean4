import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.AngularControlTransport
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.BackstepFamilyBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Transport.Differentiated
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Transport.Evaluation
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Transport.Family
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Transport.Packet
/-!
# Transporting a coupled family with its original finite bounds

Source: 03-separation.tex:106–112,1243–1256.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafIsolation.Backstep

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The comparison holds on the tested interval of the new request.
Source: 02-flags.tex:305–322,470–493 and 04-calculus.tex:46–57. -/
noncomputable def copyCoupledFamily {R : PacketRequest m n k b}
    {B : ℝ} {hle : R.backstep ≤ B} {A : ControlledPacketTests F b R Unit}
    {E : ∀ i, PacketEvaluation C (A.test i)} {q : Fin m} {ν : Space m}
    (G : CoupledFamily A E q ν)
    (tests : Unit → PacketTest F n b (R.withBackstep B hle))
    (hpath : ∀ i, (tests i).path = (A.test i).path)
    (hordinary : ∀ i, (tests i).ordinary = (A.test i).ordinary)
    (hgeometry : ∀ i, HEq (tests i).geometry (A.test i).geometry)
    (caps : FamilyCapControl tests)
    (hs : ∀ i, (A.test i).workingAnchor - R.backstep ≤ (tests i).workingAnchor - B) :
    CoupledFamily (transportControlledPacketTests A tests hpath hordinary hgeometry caps)
      (fun i => transportPacketEvaluation (hpath i) (hordinary i) (hgeometry i) (E i)) q ν where
  bounds := transportDifferentiatedPacketBounds hpath hordinary hgeometry caps hs G.bounds
  packet := by
    intro i sign
    have hthreshold :
        (transportDifferentiatedPacketBounds hpath hordinary hgeometry caps hs G.bounds).threshold =
          G.bounds.threshold := rfl
    simpa only [transportControlledPacketTests, Hilbert16.Blueprint.transportControlledPacketTests, hthreshold] using
      copyCoupledPacket (q := q) (hpath i) (hordinary i) (hgeometry i) (hs i) (G.packet i sign)
  sourceCount := G.sourceCount
  sourcePrecision := G.sourcePrecision
  sourcePrecision_positive := G.sourcePrecision_positive
  commonBound := G.commonBound
  commonBound_positive := G.commonBound_positive
  source_count := G.source_count
  source_precision := G.source_precision
  source_prefactor := G.source_prefactor
  source_cost := G.source_cost
  join_precision := G.join_precision
  join_constant := G.join_constant

end Hilbert16.PackageProofs.FirstLeafIsolation.Backstep
