import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.BackstepFamilyBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Evaluation
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Family
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Uniform
/-!
# Transport of differentiated data along the same geometry

Source: 03-separation.tex:91–112,799–817,1211–1287.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.AnchorShift

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Use the same path and geometry on the later window.
Source: 03-separation.tex:91–112,799–817,1243–1256. -/
def sourceIndexToOld
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {A : ControlledPacketTests F b R ι}
    {tests : ι → PacketTest F n b (R.withBackstep backstep hle)}
    {hp : ∀ i, (tests i).path = (A.test i).path}
    {ho : ∀ i, (tests i).ordinary = (A.test i).ordinary}
    {hg : ∀ i, HEq (tests i).geometry (A.test i).geometry}
    {caps : FamilyCapControl tests}
    {hs : ∀ i, (A.test i).workingAnchor - R.backstep ≤ (tests i).workingAnchor - backstep}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : UniformPacketBounds A E}
    (s : PacketSourceIndex (transportUniformPacketBounds hp ho hg caps hs B)) :
    PacketSourceIndex B :=
  Hilbert16.Blueprint.PacketSourceIndex.toOld s

/-- Use the same path and geometry on the later window.
Source: 03-separation.tex:91–112,799–817,1243–1256. -/
lemma packetSourceIndex_active_subset
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {A : ControlledPacketTests F b R ι}
    {tests : ι → PacketTest F n b (R.withBackstep backstep hle)}
    {hp : ∀ i, (tests i).path = (A.test i).path}
    {ho : ∀ i, (tests i).ordinary = (A.test i).ordinary}
    {hg : ∀ i, HEq (tests i).geometry (A.test i).geometry}
    {caps : FamilyCapControl tests}
    {hs : ∀ i, (A.test i).workingAnchor - R.backstep ≤ (tests i).workingAnchor - backstep}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : UniformPacketBounds A E}
    (s : PacketSourceIndex (transportUniformPacketBounds hp ho hg caps hs B)) :
    s.active ⊆ (sourceIndexToOld s).active :=
  Hilbert16.Blueprint.packetSourceIndex_active_subset s

/-- Use the same path and geometry on the later window.
Source: 03-separation.tex:91–112,799–817,1243–1256. -/
noncomputable def transportDifferentiatedPacketBounds
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {A : ControlledPacketTests F b R ι}
    {tests : ι → PacketTest F n b (R.withBackstep backstep hle)}
    (hp : ∀ i, (tests i).path = (A.test i).path)
    (ho : ∀ i, (tests i).ordinary = (A.test i).ordinary)
    (hg : ∀ i, HEq (tests i).geometry (A.test i).geometry)
    (caps : FamilyCapControl tests)
    (hs : ∀ i, (A.test i).workingAnchor - R.backstep ≤ (tests i).workingAnchor - backstep)
    {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) :
    DifferentiatedPacketBounds (transportControlledPacketTests A tests hp ho hg caps)
      (fun i => transportPacketEvaluation (hp i) (ho i) (hg i) (E i)) :=
  Hilbert16.Blueprint.transportDifferentiatedPacketBounds hp ho hg caps hs B

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.AnchorShift
