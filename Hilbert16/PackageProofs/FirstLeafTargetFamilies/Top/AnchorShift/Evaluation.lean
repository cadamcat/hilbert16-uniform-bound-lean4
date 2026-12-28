import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.BackstepFamilyBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Geometry
/-!
# Transport of evaluation data along the same geometry

Source: 03-separation.tex:91–112,799–817,1211–1287.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.AnchorShift

open Set Filter Hilbert16.Blueprint
open scoped Topology

noncomputable def transportPacketEvaluation {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {T : PacketTest F n b R} {U : PacketTest F n b (R.withBackstep backstep hle)}
    (hp : U.path = T.path) (ho : U.ordinary = T.ordinary)
    (hg : HEq U.geometry T.geometry)
    (E : PacketEvaluation C T) : PacketEvaluation C U :=
  Hilbert16.Blueprint.transportPacketEvaluation hp ho hg E

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.AnchorShift
