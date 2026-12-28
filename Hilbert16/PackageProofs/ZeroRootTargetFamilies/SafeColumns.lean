import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.AnalyticPackage
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.ColumnGap
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.EventualGoodness
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.OriginalAnchors
import Hilbert16.RootTargets.RootRequest
/-!
# Safe columns on the original root family

The original request already clears the rate reduction and search lengths.
The fixed proxy's growth threshold selects each column inside that same
backstep interval. Its reference logarithm is at most one quarter of the
anchor's, so the entire column height is strictly below the anchor height.
The proxy and all common constants remain fixed throughout these choices.

Source: 03-separation.tex:807–817,888–898,1335–1407.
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

/-- A safe column for one original member, retaining all fixed-proxy goodness. -/
structure OriginalRootColumnAt (A : OriginalRootAnalyticPackage S) (q : ℕ) where
  column : ℝ
  place : column ∈ Icc
    ((S.tests.family.test q).workingAnchor - (D.plan (rootRequest D)).working.backstep + 1)
    ((S.tests.family.test q).workingAnchor - (D.plan (rootRequest D)).working.backstep + 1 +
      (D.plan (rootRequest D)).working.safeIntervalLength)
  common_start : (S.tests.family.test q).workingAnchor -
    (D.plan (rootRequest D)).working.backstep + A.growth.backstep ≤ column
  before_anchor : column < (S.tests.family.test q).workingAnchor
  reference_backstep : 4 * (S.tests.family.test q).path.referenceLog C.firstBand column ≤
    (S.tests.family.test q).path.referenceLog C.firstBand (S.tests.family.test q).workingAnchor
  ready_forward : ∀ u, column ≤ u → A.growth.far.threshold.Ready (S.tests.family.test q).path u
  safe_growth : ∀ z ∈ closure (A.proxy.domain q), z.re = column →
    logPlusNorm (A.proxy.value q z) ≤ A.growth.constant * (A.proxy.scale q C.firstBand z).re
  good : OriginalRootProxyGoodAt A q

/-- At the root the growth has no backstep: the whole search interval
starts at the member's window start. -/
theorem original_commonStart_backstep (A : OriginalRootAnalyticPackage S) (q : ℕ) :
    (S.tests.family.test q).workingAnchor - (D.plan (rootRequest D)).working.backstep +
        A.growth.backstep ≤
      (S.tests.family.test q).workingAnchor - (D.plan (rootRequest D)).working.backstep := by
  rw [A.growth.backstep_root C.firstBand_zero, add_zero]

/-- Every point in the original search interval has the reference factor four.
The common real rate bound and the fixed request supply the entire gap. -/
theorem original_column_reference (A : OriginalRootAnalyticPackage S) (q : ℕ)
    {col : ℝ}
    (hplace : col ∈ Icc
      ((S.tests.family.test q).workingAnchor - (D.plan (rootRequest D)).working.backstep + 1)
      ((S.tests.family.test q).workingAnchor - (D.plan (rootRequest D)).working.backstep + 1 +
        (D.plan (rootRequest D)).working.safeIntervalLength)) :
    4 * (S.tests.family.test q).path.referenceLog C.firstBand col ≤
      (S.tests.family.test q).path.referenceLog C.firstBand (S.tests.family.test q).workingAnchor := by
  exact safe_interval_factor_four_of_rate (S.tests.family.test q).geometry C.firstBand
    (anchor := (S.tests.family.test q).workingAnchor)
    (backstep := (D.plan (rootRequest D)).working.backstep - 1)
    (length := (D.plan (rootRequest D)).working.safeIntervalLength) (column := col)
    D.uniform_forward_anchors.rateConstant_positive (S.rate_bound q C.firstBand)
    (by rw [(S.tests.family.test q).geometry_backstep]; linarith)
    (by linarith [rootRequest_working_gap_unit D])
    (by linarith [hplace.1]) (by linarith [hplace.2])

/-- The search interval ends strictly before the original anchor. -/
theorem original_column_before_anchor (q : ℕ) {col : ℝ}
    (hplace : col ∈ Icc
      ((S.tests.family.test q).workingAnchor - (D.plan (rootRequest D)).working.backstep + 1)
      ((S.tests.family.test q).workingAnchor - (D.plan (rootRequest D)).working.backstep + 1 +
        (D.plan (rootRequest D)).working.safeIntervalLength)) :
    col < (S.tests.family.test q).workingAnchor := by
  have hpos : 0 < D.uniform_forward_anchors.rateConstant * Real.log 4 :=
    mul_pos D.uniform_forward_anchors.rateConstant_positive (Real.log_pos (by norm_num))
  have hgap := rootRequest_working_gap_unit D
  have hhi := hplace.2
  linarith

/-- Fixed-proxy goodness supplies the readiness needed to choose a safe
column; the original rate bound supplies its reference reduction. -/
def originalRootColumnAt (A : OriginalRootAnalyticPackage S) (q : ℕ)
    (good : OriginalRootProxyGoodAt A q) : OriginalRootColumnAt A q := by
  let a := (S.tests.family.test q).workingAnchor - (D.plan (rootRequest D)).working.backstep + 1
  have hready : ∀ u ∈ Icc a (a + (D.plan (rootRequest D)).working.safeIntervalLength),
      A.growth.far.threshold.Ready (S.tests.family.test q).path u := by
    intro u hu
    exact good.eligible.2 u (by dsimp only [a] at hu; linarith [hu.1])
  let chosen := A.growth.safe_columns q a
    ((original_commonStart_backstep A q).trans (by dsimp only [a]; linarith)) hready
  let col := Classical.choose chosen
  have hspec := Classical.choose_spec chosen
  exact {
    column := col
    place := hspec.1
    common_start := (original_commonStart_backstep A q).trans
      (by have := hspec.1.1; dsimp only [a] at this; linarith)
    before_anchor := original_column_before_anchor q hspec.1
    reference_backstep := original_column_reference A q hspec.1
    ready_forward := fun u hu => good.eligible.2 u
      (by have := hspec.1.1; dsimp only [a] at this; linarith)
    safe_growth := hspec.2
    good := good }

namespace OriginalRootColumnAt

variable {A : OriginalRootAnalyticPackage S} {q : ℕ}

/-- The whole closed-column height is strictly below the original anchor. -/
theorem beyond_height (L : OriginalRootColumnAt A q) :
    sSup (leftProxyHeights A.proxy q L.column) <
      A.proxy.x q (((S.tests.family.test q).workingAnchor : ℝ) : ℂ) := by
  have hfrac := L.good.fraction L.column L.place.1 L.reference_backstep
  have hpos := L.good.anchor_positive
  linarith

end OriginalRootColumnAt

/-- The same fixed proxy has safe columns with every shape and height guard
on one common final tail of its original family. -/
theorem originalRoot_eventually_columns (A : OriginalRootAnalyticPackage S) :
    ∀ᶠ q in atTop, Nonempty (OriginalRootColumnAt A q) := by
  filter_upwards [originalRoot_eventually_good A] with q hgood
  exact ⟨originalRootColumnAt A q hgood⟩

end Hilbert16.PackageProofs.ZeroRootTargetFamilies
