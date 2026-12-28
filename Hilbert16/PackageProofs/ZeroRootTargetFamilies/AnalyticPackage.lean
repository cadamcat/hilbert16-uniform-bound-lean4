import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.Sources.SeparationCoupledGrowth
import Hilbert16.Blueprint.FlagCalculus.Sources.SeparationHolomorphicProxies
import Hilbert16.Blueprint.FlagCalculus.Sources.SeparationSourceEnvelope
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.PackageProofs.SourceRatios.BoundedMechanisms
import Hilbert16.PackageProofs.SourceRatios.CutoffGtEscape
import Hilbert16.PackageProofs.SourceRatios.EscapeExponential
import Hilbert16.PackageProofs.SourceRatios.LargeMechanisms
import Hilbert16.PackageProofs.SourceRatios.TargetComparisons
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.AnchorValues
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.OriginalAnchors
import Hilbert16.RootTargets.RootRequest
/-!
# The analytic package on the original root family

The source envelope, proxies, growth and source ratios are chosen together
on one fixed root coupling. The first-band hypotheses allow the root
estimates to be used before choosing any later thresholds or columns.

Source: 03-separation.tex:321–500,522–795,1335–1407.
-/

noncomputable section

namespace Hilbert16.PackageProofs.ZeroRootTargetFamilies

open Hilbert16.Blueprint Hilbert16.RootTargets

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}
  {T : PacketTargets C (D.plan (rootRequest D)).working}

/-- One choice of all analytic data on the same original root coupling. -/
structure OriginalRootAnalyticPackage (S : OriginalRootAnchors D T) where
  sources : CoupledSourceEnvelope S.coupled
  proxy : CoupledProxyFamily S.coupled
  growth : CoupledProxyGrowth S.coupled proxy
  ratios : CoupledSourceRatios S.coupled proxy

/-- Construct the analytic data from the root estimates and the original
common first-band controls. -/
def originalRootAnalyticPackage (S : OriginalRootAnchors D T) :
    OriginalRootAnalyticPackage S := by
  let env := (Packages.separation_source_envelope S.coupled S.control).some
  let proxy := (Packages.separation_holomorphic_proxies S.coupled S.control env
    C.firstBand_zero).some
  obtain ⟨_, hgrowth⟩ := Packages.separation_coupled_growth S.coupled S.control proxy
    C.firstBand_zero
  let growth := hgrowth.some
  exact {
    sources := env
    proxy := proxy
    growth := growth
    ratios := (Packages.separation_source_ratios S.coupled S.control env proxy growth).some }

end Hilbert16.PackageProofs.ZeroRootTargetFamilies
