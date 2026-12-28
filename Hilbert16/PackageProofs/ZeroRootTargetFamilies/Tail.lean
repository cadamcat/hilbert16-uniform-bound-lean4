import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.AnalyticPackage
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.AnchorValues
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.EventualGoodness
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.OriginalAnchors
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.OriginalSelection
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.Reindex
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.SafeColumns
import Hilbert16.RootTargets.RootControl
import Hilbert16.RootTargets.RootRequest
/-!
# One common tail of the original root construction

The proxy is chosen before its final tail. Every family member, evaluation,
source datum, selected history and analytic function is then restricted by
that same index map. The safe columns retain their whole-column estimates
and strict anchor-height gaps without choosing any new analytic package.

Source: 03-separation.tex:222–227,807–817,888–898,1211–1224,1335–1407.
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

/-- One common tail whose members already have their actual safe columns. -/
structure OriginalRootTail (A : OriginalRootAnalyticPackage S) where
  start : ℕ
  member : ∀ q : ℕ, OriginalRootColumnAt A (q + start)

/-- Produce a common tail from the fixed original analytic package. -/
def originalRootTail (A : OriginalRootAnalyticPackage S) : OriginalRootTail A :=
  Classical.choice <| by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (originalRoot_eventually_columns A)
    exact ⟨{ start := N, member := fun q => Classical.choice (hN (q + N) (by omega)) }⟩

namespace OriginalRootTail

variable {A : OriginalRootAnalyticPackage S}

/-- The single index map used for every piece of the final family. -/
def index (W : OriginalRootTail A) (q : ℕ) : ℕ := q + W.start

theorem index_strictMono (W : OriginalRootTail A) : StrictMono W.index :=
  fun _ _ h => Nat.add_lt_add_right h _

/-- The same tests on the common tail. -/
def family (W : OriginalRootTail A) :
    ControlledPacketTests F b (D.plan (rootRequest D)).working ℕ :=
  S.tests.family.reindex W.index

/-- The same evaluations and lifts on the common tail. -/
def evaluation (W : OriginalRootTail A) (q : ℕ) : PacketEvaluation C (W.family.test q) :=
  S.tests.evaluation (W.index q)

/-- The same coupling, including its common differentiated bounds. -/
def coupled (W : OriginalRootTail A) : CoupledFamily W.family W.evaluation C.firstBand 0 :=
  reindexCoupled S.coupled W.index

/-- The root control from the same restricted bounds and uniform data. -/
def control (W : OriginalRootTail A) : CoupledQuantitativeControl W.coupled :=
  rootQuantitativeControl W.family W.evaluation C.firstBand_zero
    (S.bounds.onSubfamily W.index) (reindexUniform S.uniform W.index)

/-- Every source datum and numerical constant is restricted by the same map. -/
def sources (W : OriginalRootTail A) : CoupledSourceEnvelope W.coupled where
  far := reindexFar A.sources.far W.index
  costConstant := A.sources.costConstant
  costConstant_positive := A.sources.costConstant_positive
  amplitude := A.sources.amplitude
  amplitude_positive := A.sources.amplitude_positive
  double_exponential := fun q => A.sources.double_exponential (W.index q)
  spare_cost := fun q => A.sources.spare_cost (W.index q)

/-- The fixed proxy restricted to the common tail. -/
def proxy (W : OriginalRootTail A) : CoupledProxyFamily W.coupled :=
  reindexProxy A.proxy W.index

/-- The same growth data restricted to the common tail. -/
def growth (W : OriginalRootTail A) : CoupledProxyGrowth W.coupled W.proxy :=
  reindexGrowth A.growth W.index

/-- The same ratios restricted to the common tail. -/
def ratios (W : OriginalRootTail A) : CoupledSourceRatios W.coupled W.proxy :=
  reindexRatios A.ratios W.index

/-- The complete selected supply is retained; its selected histories are restricted. -/
def selected (W : OriginalRootTail A) (P : OriginalRootSelection S) :
    SelectedCoupledFamily P.supply W.coupled :=
  reindexSelected P.selected W.index

/-- The actual safe columns and all their whole-column and frontier guards. -/
def columns (W : OriginalRootTail A) : CoupledLeftColumns W.coupled W.proxy W.growth where
  column := fun q => (W.member q).column
  backstep := fun q => (le_add_of_nonneg_right zero_le_one).trans (W.member q).place.1
  commonStart_backstep := fun q => (W.member q).common_start
  before_anchor := fun q => (W.member q).before_anchor.le
  barrier_regular := fun q => (W.member q).good.barrier_regular _
    ((le_add_of_nonneg_right zero_le_one).trans (W.member q).place.1)
  reference_backstep := fun q => (W.member q).reference_backstep
  ready_forward := fun q => (W.member q).ready_forward
  safe_growth := fun q => (W.member q).safe_growth
  heights_bounded := fun q => (W.member q).good.heights_bounded _ (W.member q).place.1
  heights_nonempty := fun q => (W.member q).good.heights_nonempty _ (W.member q).place.1
  height_nonnegative := fun q => (W.member q).good.height_nonnegative _ (W.member q).place.1
  frontier := fun q => (W.member q).good.frontier _ (W.member q).place.1

theorem anchor_domain (W : OriginalRootTail A) (q : ℕ) :
    (((W.family.test q).workingAnchor : ℝ) : ℂ) ∈ W.proxy.domain q :=
  ⟨true, (W.member q).good.anchor_domain⟩

theorem after_left (W : OriginalRootTail A) (q : ℕ) :
    W.columns.column q < (W.family.test q).workingAnchor :=
  (W.member q).before_anchor

theorem beyond_height (W : OriginalRootTail A) (q : ℕ) :
    sSup (leftProxyHeights W.proxy q (W.columns.column q)) <
      W.proxy.x q (W.family.test q).workingAnchor :=
  (W.member q).beyond_height

theorem target_value (W : OriginalRootTail A) (q : ℕ) :
    T.actualValue (S.tests.subsequence (W.index q)) =
      W.proxy.value q (W.family.test q).workingAnchor :=
  S.proxy_actualValue A.proxy (W.index q) (W.member q).good.anchor_domain

end OriginalRootTail

end Hilbert16.PackageProofs.ZeroRootTargetFamilies
