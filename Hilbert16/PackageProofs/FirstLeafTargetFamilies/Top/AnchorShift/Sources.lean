import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.BackstepFamilyBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Evaluation
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Transitions
/-!
# Transport of sources data along the same geometry

Source: 03-separation.tex:91–112,799–817,1211–1287.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.AnchorShift

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Use the same path and geometry on the later window.
Source: 03-separation.tex:91–112,799–817,1243–1256. -/
lemma transportSafeColumn {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {T : PacketTest F n b R} {U : PacketTest F n b (R.withBackstep backstep hle)}
    (hp : U.path = T.path) (ho : U.ordinary = T.ordinary)
    (hg : HEq U.geometry T.geometry)
    (hs : T.workingAnchor - R.backstep ≤ U.workingAnchor - backstep)
    {E : PacketEvaluation C T} {H : RateThreshold m} {K u : ℝ}
    (sc : SafeColumn E H K u) :
    SafeColumn (transportPacketEvaluation hp ho hg E) H K u :=
  Hilbert16.Blueprint.transportSafeColumn hp ho hg hs sc

/-- Use the same path and geometry on the later window.
Source: 03-separation.tex:91–112,799–817,1243–1256. -/
def transportPacketSource {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {T : PacketTest F n b R} {U : PacketTest F n b (R.withBackstep backstep hle)}
    (hp : U.path = T.path) (ho : U.ordinary = T.ordinary)
    (hg : HEq U.geometry T.geometry)
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (s : PacketSource E sign j H) :
    PacketSource (transportPacketEvaluation hp ho hg E) sign j H :=
  Hilbert16.Blueprint.transportPacketSource hp ho hg s

/-- Use the same path and geometry on the later window.
Source: 03-separation.tex:91–112,799–817,1243–1256. -/
def transportSourceDecomposition {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {T : PacketTest F n b R} {U : PacketTest F n b (R.withBackstep backstep hle)}
    (hp : U.path = T.path) (ho : U.ordinary = T.ordinary)
    (hg : HEq U.geometry T.geometry)
    (hs : T.workingAnchor - R.backstep ≤ U.workingAnchor - backstep)
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m}
    (a : PacketAtom C) (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (H : RateThreshold m)
    (sd : SourceDecomposition E sign j a word direction H) :
    SourceDecomposition (transportPacketEvaluation hp ho hg E) sign j a word direction H :=
  Hilbert16.Blueprint.transportSourceDecomposition hp ho hg hs a word direction H sd

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.AnchorShift
