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
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Formula
/-!
# Transport of transitions data along the same geometry

Source: 03-separation.tex:91–112,799–817,1211–1287.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.AnchorShift

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Use the same path and geometry on the later window.
Source: 03-separation.tex:91–112,799–817,1243–1256. -/
noncomputable def transportUniformTransition {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {A : ControlledPacketTests F b R ι}
    {tests : ι → PacketTest F n b (R.withBackstep backstep hle)}
    (hp : ∀ i, (tests i).path = (A.test i).path)
    (ho : ∀ i, (tests i).ordinary = (A.test i).ordinary)
    (hg : ∀ i, HEq (tests i).geometry (A.test i).geometry)
    (caps : FamilyCapControl tests)
    (hs : ∀ i, (A.test i).workingAnchor - R.backstep ≤ (tests i).workingAnchor - backstep)
    {E : ∀ i, PacketEvaluation C (A.test i)}
    (t : TransitionRequest m) (H : RateThreshold m) (K : ℝ)
    (ut : UniformTransition A E t H K) :
    UniformTransition (transportControlledPacketTests A tests hp ho hg caps)
      (fun i => transportPacketEvaluation (hp i) (ho i) (hg i) (E i))
      t H K :=
  Hilbert16.Blueprint.transportUniformTransition hp ho hg caps hs t H K ut

/-- Use the same path and geometry on the later window.
Source: 03-separation.tex:91–112,799–817,1243–1256. -/
noncomputable def transportUniformBackgroundTransition {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {A : ControlledPacketTests F b R ι}
    {tests : ι → PacketTest F n b (R.withBackstep backstep hle)}
    (hp : ∀ i, (tests i).path = (A.test i).path)
    (ho : ∀ i, (tests i).ordinary = (A.test i).ordinary)
    (hg : ∀ i, HEq (tests i).geometry (A.test i).geometry)
    (caps : FamilyCapControl tests)
    (hs : ∀ i, (A.test i).workingAnchor - R.backstep ≤ (tests i).workingAnchor - backstep)
    {E : ∀ i, PacketEvaluation C (A.test i)}
    (l : Fin m) (sign : Bool) (j : Fin m) (M : ℝ) (H : RateThreshold m) (K : ℝ)
    (ubt : UniformBackgroundTransition A E l sign j M H K) :
    UniformBackgroundTransition (transportControlledPacketTests A tests hp ho hg caps)
      (fun i => transportPacketEvaluation (hp i) (ho i) (hg i) (E i))
      l sign j M H K :=
  Hilbert16.Blueprint.transportUniformBackgroundTransition hp ho hg caps hs l sign j M H K ubt

/-- Use the same path and geometry on the later window.
Source: 03-separation.tex:91–112,799–817,1243–1256. -/
noncomputable def transportUniformBackgroundLabelTransition {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {A : ControlledPacketTests F b R ι}
    {tests : ι → PacketTest F n b (R.withBackstep backstep hle)}
    (hp : ∀ i, (tests i).path = (A.test i).path)
    (ho : ∀ i, (tests i).ordinary = (A.test i).ordinary)
    (hg : ∀ i, HEq (tests i).geometry (A.test i).geometry)
    (caps : FamilyCapControl tests)
    (hs : ∀ i, (A.test i).workingAnchor - R.backstep ≤ (tests i).workingAnchor - backstep)
    {E : ∀ i, PacketEvaluation C (A.test i)}
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ) (H : RateThreshold m)
    (K : ℝ)
    (ubt : UniformBackgroundLabelTransition A E l sign j α M H K) :
    UniformBackgroundLabelTransition (transportControlledPacketTests A tests hp ho hg caps)
      (fun i => transportPacketEvaluation (hp i) (ho i) (hg i) (E i))
      l sign j α M H K :=
  Hilbert16.Blueprint.transportUniformBackgroundLabelTransition hp ho hg caps hs l sign j α M H K ubt

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.AnchorShift
