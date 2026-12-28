import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.BackstepFamilyBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Controls
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Geometry
/-!
# Transport of family data along the same geometry

Source: 03-separation.tex:91–112,799–817,1211–1287.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.AnchorShift

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Tests with the same geometry have the same cut: the common start is the cut of each. -/
private theorem transport_cut_le {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} {backstep : ℝ} {hle : R.backstep ≤ backstep}
    (A : ControlledPacketTests F b R ι)
    (tests : ι → PacketTest F n b (R.withBackstep backstep hle))
    (hp : ∀ i, (tests i).path = (A.test i).path)
    (hg : ∀ i, HEq (tests i).geometry (A.test i).geometry) (i : ι) {u : ℝ}
    (hf : (tests i).workingAnchor - (R.withBackstep backstep hle).backstep ≤ u) :
    (A.test i).workingAnchor - R.backstep ≤ u := by
  rw [← (A.test i).geometry_backstep, ← geometry_commonStart_eq (hp i) (hg i),
    (tests i).geometry_backstep]
  exact hf

/-- The comparison holds on the tested interval of the new request.
Source: 02-flags.tex:305–322,470–493 and 04-calculus.tex:46–57. -/
noncomputable def transportControlledPacketTests {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type}
    {backstep : ℝ} {hle : R.backstep ≤ backstep}
    (A : ControlledPacketTests F b R ι)
    (tests : ι → PacketTest F n b (R.withBackstep backstep hle))
    (hp : ∀ i, (tests i).path = (A.test i).path)
    (ho : ∀ i, (tests i).ordinary = (A.test i).ordinary)
    (hg : ∀ i, HEq (tests i).geometry (A.test i).geometry)
    (caps : FamilyCapControl tests) :
    ControlledPacketTests F b (R.withBackstep backstep hle) ι :=
  Hilbert16.Blueprint.transportControlledPacketTests A tests hp ho hg caps

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.AnchorShift
