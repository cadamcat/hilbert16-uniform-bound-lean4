import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.AnalyticPackage
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.AnchorDivergence
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.OriginalAnchors
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.ProxyAnchors
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.ProxyFrontier
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.ProxyHeights
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.ProxyRegularity
import Hilbert16.RootTargets.RootRequest
/-!
# Eventual goodness of the fixed original root proxy

The analytic package is fixed before its thresholds and the common tail.
All column heights and all cuts of the original backstep window share that
same tail. No preliminary order or later weight enters its choice.

Source: 03-separation.tex:321–433,807–848,888–898,1335–1407.
-/

noncomputable section

namespace Hilbert16.PackageProofs.ZeroRootTargetFamilies

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.RootTargets

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}
  {T : PacketTargets C (D.plan (rootRequest D)).working}
  {S : OriginalRootAnchors D T}

/-- Simultaneous goodness for all columns and cuts in one original member. -/
structure OriginalRootProxyGoodAt (A : OriginalRootAnalyticPackage S) (q : ℕ) :
    Prop where
  eligible : (S.tests.family.test q).BackstepEligible A.growth.far.threshold
  proxy_eligible : (S.tests.family.test q).BackstepEligible A.proxy.far.threshold
  narrow_start : (A.proxy.narrowing q).geometry.commonStart <
    (S.tests.family.test q).workingAnchor
  anchor_domain : (((S.tests.family.test q).workingAnchor : ℝ) : ℂ) ∈
    coupledDomain (A.proxy.narrowing q).geometry true C.firstBand
  central : (((S.tests.family.test q).workingAnchor : ℝ) : ℂ) ∈
    centralCoupledTargets A.proxy q
  anchor_positive : 0 < A.proxy.x q (((S.tests.family.test q).workingAnchor : ℝ) : ℂ)
  fraction : ∀ col : ℝ,
    (S.tests.family.test q).workingAnchor - (D.plan (rootRequest D)).working.backstep + 1 ≤ col →
    4 * (S.tests.family.test q).path.referenceLog C.firstBand col ≤
      (S.tests.family.test q).path.referenceLog C.firstBand
        (S.tests.family.test q).workingAnchor →
    sSup (leftProxyHeights A.proxy q col) ≤
      (1 / 2 : ℝ) * A.proxy.x q (((S.tests.family.test q).workingAnchor : ℝ) : ℂ)
  barrier_regular : ∀ left : ℝ,
    (S.tests.family.test q).workingAnchor - (D.plan (rootRequest D)).working.backstep ≤ left →
    DiffContOnCl ℂ (A.proxy.barrier q) (A.proxy.domain q ∩ {w : ℂ | left < w.re})
  heights_bounded : ∀ col : ℝ,
    (S.tests.family.test q).workingAnchor - (D.plan (rootRequest D)).working.backstep + 1 ≤ col →
    BddAbove (leftProxyHeights A.proxy q col)
  heights_nonempty : ∀ col : ℝ,
    (S.tests.family.test q).workingAnchor - (D.plan (rootRequest D)).working.backstep + 1 ≤ col →
    (leftProxyHeights A.proxy q col).Nonempty
  height_nonnegative : ∀ col : ℝ,
    (S.tests.family.test q).workingAnchor - (D.plan (rootRequest D)).working.backstep + 1 ≤ col →
    0 ≤ sSup (leftProxyHeights A.proxy q col)
  frontier : ∀ left : ℝ,
    (S.tests.family.test q).workingAnchor - (D.plan (rootRequest D)).working.backstep + 1 ≤ left →
    ∀ z, z ∈ frontier (A.proxy.domain q ∩ {w : ℂ | left < w.re}) →
      z.re = left ∨ A.proxy.x q z = 0

/-- Every original member on one common tail has all fixed-proxy goodness
properties, including true lateral anchor admission and whole-column heights. -/
theorem originalRoot_eventually_good (A : OriginalRootAnalyticPackage S) :
    ∀ᶠ q in atTop, OriginalRootProxyGoodAt A q := by
  have heg := eventually_eligible S.forward C.firstBand
    A.growth.far.threshold A.growth.far.expressions
  have hep := eventually_eligible S.forward C.firstBand
    A.proxy.far.threshold A.proxy.far.expressions
  have hmargin {q : ℕ} {u : ℝ} :
      0 < C.firstBand.val → (S.tests.family.test q).geometry.commonStart + 1 ≤ u := by
    intro h
    rw [C.firstBand_zero] at h
    omega
  have hB1 : 1 ≤ (D.plan (rootRequest D)).working.backstep := by
    have hback : rootBackstep D ≤ (D.plan (rootRequest D)).working.backstep :=
      (D.plan (rootRequest D)).refines.2.2.2.2.2.2.2.2.2.2.1
    have hm : 0 ≤ D.uniform_forward_anchors.rateConstant * Real.log 4 :=
      mul_nonneg D.uniform_forward_anchors.rateConstant_positive.le
        (Real.log_nonneg (by norm_num))
    unfold rootBackstep at hback
    linarith
  have hadm : ∀ᶠ q in atTop,
      (((S.tests.family.test q).workingAnchor : ℝ) : ℂ) ∈ A.proxy.domain q := by
    filter_upwards [hep] with q hq
    exact A.proxy.full_forward_of_eligible q hq _ (by linarith [hB1]) hmargin
  have hcent := eventually_root_central_anchors A.proxy C.firstBand_zero
    (anchor_tendsto_atTop S.tests) hadm
  have hfrac := eventually_column_height_fraction A.proxy A.ratios S.forward hcent
    (ρ := 1 / 2) (by norm_num)
  have hbar := eventually_barrier_regular A.proxy S.forward
    (D.plan (rootRequest D)).working.backstep (by linarith)
  filter_upwards [heg, hep, hcent, hfrac, hbar] with q hg hp hc hf hb
  have hstart := proxy_commonStart_lt_of_backstepEligible A.proxy q hp hmargin
  have ha : (A.proxy.narrowing q).geometry.commonStart <
      (S.tests.family.test q).workingAnchor := by
    linarith [hB1]
  exact {
    eligible := hg
    proxy_eligible := hp
    narrow_start := ha
    anchor_domain := real_mem_coupled_domain _ true C.firstBand _ ha
    central := hc
    anchor_positive := hf.1
    fraction := fun col hcol h4 => hf.2 hp col hcol hmargin h4
    barrier_regular := hb
    heights_bounded := fun col hcol => (proxy_heights A.proxy q hp col hcol hmargin).1
    heights_nonempty := fun col hcol => (proxy_heights A.proxy q hp col hcol hmargin).2.1
    height_nonnegative := fun col hcol => (proxy_heights A.proxy q hp col hcol hmargin).2.2
    frontier := fun left hleft z hz =>
      proxy_cut_frontier_of_commonStart_le A.proxy q (hstart.le.trans hleft) hz }

end Hilbert16.PackageProofs.ZeroRootTargetFamilies
