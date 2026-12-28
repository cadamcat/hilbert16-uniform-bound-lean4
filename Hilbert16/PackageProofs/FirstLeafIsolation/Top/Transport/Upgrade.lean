import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Transport.Moved
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Transport.MovedProxies
/-!
# Estimates on the original coupling after moving the working anchor

The proxy values, domains, path and actual raw jets remain fixed. An
upgrade at the later anchor therefore changes only the anchor margin.
Source: 03-separation.tex:106–112,1243–1256.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafIsolation.Backstep

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {A : ControlledPacketTests F b R Unit} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} (G : CoupledFamily A E p ell)
  (B : ℝ) (hle : R.backstep ≤ B) (a : ℝ)
  (ha : ∀ i, (A.test i).workingAnchor ≤ a)
  (hord : ∀ i, (A.test i).ordinary.start ≤ a - B)
  (hpath : ∀ i, (A.test i).path.start ≤ a - B)
  (hgeo : ∀ i, (A.test i).workingAnchor - R.backstep = a - B)
  (B₀ : CoupledProxyFamily G)

theorem moved_preliminary (preliminary : PreliminaryCoupledDecay G B₀) :
    PreliminaryCoupledDecay (movedCoupled B hle a ha hord hpath hgeo G)
      (movedProxies G B hle a ha hord hpath hgeo B₀) := by
  intro i N hN
  exact preliminary i N hN

noncomputable def moved_upgrade_back
    (upgrade : PrecedingTransitionUpgrade (movedCoupled B hle a ha hord hpath hgeo G)
      (movedProxies G B hle a ha hord hpath hgeo B₀)) :
    PrecedingTransitionUpgrade G B₀ where
  constant := upgrade.constant
  constant_positive := upgrade.constant_positive
  precision := upgrade.precision
  precision_positive := upgrade.precision_positive
  anchorMargin := upgrade.anchorMargin + (a - (A.test ()).workingAnchor)
  anchorMargin_nonnegative := add_nonneg upgrade.anchorMargin_nonnegative
    (sub_nonneg.mpr (ha ()))
  far := {
    threshold := upgrade.far.threshold
    expressions := upgrade.far.expressions
    packet_ready := upgrade.far.packet_ready }
  bound := by
    intro i sign hprev z hz hanchor hready
    cases i
    have hanchor' : a + upgrade.anchorMargin ≤ z.re := by
      change (A.test ()).workingAnchor +
        (upgrade.anchorMargin + (a - (A.test ()).workingAnchor)) ≤ z.re at hanchor
      linarith
    exact upgrade.bound () sign hprev z hz hanchor' hready

end Hilbert16.PackageProofs.FirstLeafIsolation.Backstep
