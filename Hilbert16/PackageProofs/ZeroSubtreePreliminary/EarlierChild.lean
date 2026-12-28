import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.FreeRuleAvailability
import Hilbert16.Blueprint.FlagCalculus.Isolation
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.Sources.SeparationSourceEnvelope
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.NarrowingStartColumns.Part1
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.ChildUpgradeTransport.Components
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Columns.Actual
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Transport.Moved
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Transport.MovedControl
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Transport.MovedProxies
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Transport.Upgrade
import Hilbert16.Separation.WeightedMaximumPackage
import Hilbert16.Separation.WideRectanglePackage
import Hilbert16.ZeroTargets.AnalyticDepth
/-!
# Passing an earlier zero child

The deeper child's preliminary decay is weighted on the same coupling at
one later working anchor. Its actual raw upgrade returns to the original
anchor before transport to the parent.
Source: 03-separation.tex:106–112,799–817,1240–1256.
-/

noncomputable section
namespace Hilbert16.PackageProofs.ZeroSubtreePreliminary
open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.FirstLeafIsolation.Backstep
open Hilbert16.PackageProofs.FirstLeafIsolation.LeftColumns
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {G : SelectedCoupledPrefix V p ell}
  {c : ℝ} {hp : p.val + 1 < m}

/-- A deeper preliminary estimate supplies the actual earlier-child raw
upgrade with no new left-column premise.
Source: 03-separation.tex:1243–1256. -/
theorem earlier_child_upgrade_of_preliminary
    (earlier : EarlierChildrenUpgraded G c)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (preliminary : ∀ (I : ChildIsolation G c earlier hp)
      (B : CoupledProxyFamily I.next.coupled), PreliminaryCoupledDecay I.next.coupled B) :
    Nonempty (EarlierChildUpgrade G c) := by
  classical
  let I := (Packages.separation_finite_child_isolation G c earlier hp).some
  let S₀ := (Packages.separation_source_envelope I.next.coupled I.next.control).some
  let B₀ := (coupled_holomorphic_proxies_proof I.next.coupled I.next.control S₀).some
  let g₀ := (coupled_growth_propagation_proof I.next.coupled I.next.control B₀).2.some
  obtain ⟨backstep, anchor, hle, ha, hord, hpath, hgeo, ⟨columns⟩⟩ :=
    exists_moved_left_columns I.next.coupled B₀ g₀
  let moved := movedCoupled backstep hle anchor ha hord hpath hgeo I.next.coupled
  let proxies := movedProxies I.next.coupled backstep hle anchor ha hord hpath hgeo B₀
  let growth := movedGrowth I.next.coupled backstep hle anchor ha hord hpath hgeo B₀ g₀
  let control := movedControl I.next.coupled backstep hle anchor ha hord hpath hgeo I.next.control
  let sources := (Packages.separation_source_envelope moved control).some
  let ratios := (Packages.separation_source_ratios moved control sources proxies growth).some
  have prelim : PreliminaryCoupledDecay moved proxies :=
    moved_preliminary I.next.coupled backstep hle anchor ha hord hpath hgeo B₀
      (preliminary I B₀)
  let weighted := (Packages.separation_weighted_maximum_proof moved control sources proxies
    growth ratios columns prelim).some
  have rules : (movedFamily backstep hle anchor ha hord hpath hgeo).PrecedingFreeRules
      (⟨p.val + 1, hp⟩ : Fin m) := by
    intro i _ t _
    cases i
    exact (V.free_rules I.next.history).exists_freeNodeRule t
  let bounded := (Packages.separation_bounded_slope_suppression moved control sources proxies
    growth ratios columns weighted).some
  let central := (Packages.separation_large_slope_central moved control sources proxies
    growth ratios columns weighted).some
  let upgrade := (Packages.separation_wide_rectangle_upgrade_proof moved control sources proxies
    growth ratios bounded central (narrowing_commonStart_le_anchor columns) rules).some
  let restored := moved_upgrade_back I.next.coupled backstep hle anchor ha hord hpath hgeo B₀ upgrade
  exact Hilbert16.PackageProofs.ChildUpgradeTransport.separation_child_upgrade_transport_proof I B₀ restored zero

end Hilbert16.PackageProofs.ZeroSubtreePreliminary
