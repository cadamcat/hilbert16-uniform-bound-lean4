import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagCalculus.ReindexedTests
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.BackstepFamilyBounds
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftSameGeometry
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthSameGeometry
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketDesign.Bridge
import Hilbert16.RootTargets.RootJoint
import Hilbert16.RootTargets.RootRequest
import Hilbert16.RootTargets.RootSupply
namespace Hilbert16.Blueprint

/-- The root request already fixes the backstep. Restrict its original
bounds along the same tail map as the tests and their evaluations.
Source: 03-separation.tex:91–112,1335–1374 and 04-calculus.tex:46–77. -/
noncomputable def root_enlarged_family_bounds
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C}
    {T : PacketTargets C
      (D.plan (Hilbert16.RootTargets.rootRequest D)).working}
    {S : Hilbert16.RootTargets.RootAnchorSupply D T}
    (J : Hilbert16.RootTargets.RootJointFamily S) :
    DifferentiatedPacketBounds (Hilbert16.RootTargets.jointEnlargeFamily J)
      (Hilbert16.RootTargets.jointEnlargeEvals J) := by
  exact J.B.onSubfamily (Hilbert16.RootTargets.jointTailShift J)

end Hilbert16.Blueprint
