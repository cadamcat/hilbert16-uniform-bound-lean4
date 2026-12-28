import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.TargetFamilies
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.AnalyticPackage
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.AnchorValues
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.OriginalAnchors
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.OriginalSelection
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.Retarget
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.RoomPlan
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.Tail
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.TargetSubsequence
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RootTargets.RootRequest
/-!
# Exact vanishing at real targets

The common root family fixes its supported sources and safe left columns
before the weight varies. Its actual target heights exceed the entire left
column height. Arbitrary preliminary orders can then have individual return
times, and the root weighted maximum gives exact zero.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}

/-- One jointly controlled root family through a subsequence of real targets.
The sufficient fixed backstep, real reference-log reduction and whole-column
height comparison are part of the constructed geometry. No zero estimate is
assumed here, and no common start for deeper preliminary orders is required.
Source: 03-separation.tex:807–817,888–898,1211–1287,1335–1407. -/
structure ZeroRootTargetFamily (C : PacketCore Tag F n b) (D : PacketData C)
    (T : PacketTargets C R) (indices : ℕ → ℕ) where
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  actual_indices : StrictMono (indices ∘ subsequence)
  request : PacketRequest m n k b
  family : ControlledPacketTests F b request ℕ
  evaluation : ∀ q, PacketEvaluation C (family.test q)
  supply : PacketPathSupply C D
  coupled : CoupledFamily family evaluation C.firstBand 0
  selected : SelectedCoupledFamily supply coupled
  control : CoupledQuantitativeControl coupled
  sources : CoupledSourceEnvelope coupled
  proxy : CoupledProxyFamily coupled
  growth : CoupledProxyGrowth coupled proxy
  ratios : CoupledSourceRatios coupled proxy
  columns : CoupledLeftColumns coupled proxy growth
  anchor_input : ∀ q, (family.test q).input (family.test q).workingAnchor =
    fun j => (T.point (indices (subsequence q)) j : ℂ)
  anchor_lift : ∀ q, (evaluation q).lift true C.firstBand =
    T.lift (indices (subsequence q))
  anchor_domain : ∀ q, (((family.test q).workingAnchor : ℝ) : ℂ) ∈ proxy.domain q
  after_left : ∀ q, columns.column q < (family.test q).workingAnchor
  beyond_height : ∀ q, sSup (leftProxyHeights proxy q (columns.column q)) <
    proxy.x q (family.test q).workingAnchor
  target_value : ∀ q, T.actualValue (indices (subsequence q)) =
    proxy.value q (family.test q).workingAnchor

/-- The real root construction chooses its finite request before arbitrary
target sequences. Further subsequences are sufficient for exact eventual
vanishing, by the principal filter of the singleton zero.
Source: 03-separation.tex:222–227,1211–1287,1335–1407. -/
structure ZeroRootTargetPlan (C : PacketCore Tag F n b) (D : PacketData C) where
  plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R
  targets : ∀ (R : PacketRequest m n k b) (T : PacketTargets C (plan R).working)
    (indices : ℕ → ℕ), Tendsto indices atTop atTop →
      Nonempty (ZeroRootTargetFamily C D T indices)

namespace Packages

/-- Construct the controlled actual root functions through real targets with
one sufficiently large backstep and safe columns in its fixed intervals.
Use common reference-rate lower bounds to obtain the factor-four reduction
and the strict proxy-height comparison at the anchors. Retain the actual
central inputs and real lifts. All choices precede any weight and do not
assume the eventual vanishing being proved.
Source: 03-separation.tex:807–817,888–898,1211–1287,1335–1407. -/
theorem separation_zero_root_target_families (C : PacketCore Tag F n b) (D : PacketData C) :
    Nonempty (ZeroRootTargetPlan C D) := by
  refine ⟨{ plan := fun R => (Hilbert16.PackageProofs.ZeroRootTargetFamilies.rootRoomPlan D R).plan
            targets := ?_ }⟩
  intro R T indices hind
  obtain ⟨sub, hsub, hc, ⟨S⟩⟩ :=
    Hilbert16.PackageProofs.ZeroRootTargetFamilies.receding_original_root_anchors D R T indices hind
  let P := Hilbert16.PackageProofs.ZeroRootTargetFamilies.originalRootSelection S
  let A := Hilbert16.PackageProofs.ZeroRootTargetFamilies.originalRootAnalyticPackage S
  let W := Hilbert16.PackageProofs.ZeroRootTargetFamilies.originalRootTail A
  exact ⟨{
    subsequence := sub ∘ S.tests.subsequence ∘ W.index
    strictMono := hsub.comp (S.tests.strictMono.comp W.index_strictMono)
    actual_indices := hc.comp (S.tests.strictMono.comp W.index_strictMono)
    request := (D.plan (Hilbert16.RootTargets.rootRequest D)).working
    family := W.family
    evaluation := W.evaluation
    supply := P.supply
    coupled := W.coupled
    selected := W.selected P
    control := W.control
    sources := W.sources
    proxy := W.proxy
    growth := W.growth
    ratios := W.ratios
    columns := W.columns
    anchor_input := fun q => S.tests.anchor_input (W.index q)
    anchor_lift := fun q => S.anchor_lift (W.index q) true
    anchor_domain := W.anchor_domain
    after_left := W.after_left
    beyond_height := W.beyond_height
    target_value := W.target_value }⟩

end Packages

/-- Zero terminal arrays give the entire zero subtree at the first band. -/
theorem root_subtree_zero (zero : C.tree.array.IsZero) :
    CoupledSubtreeZero C C.firstBand 0 := by
  intro sign ν _
  exact zero sign ν

/-- The existing weighted root conclusion applies at each actual target
after the constructor's strict left-height comparison. -/
theorem ZeroRootTargetFamily.target_zero {T : PacketTargets C R} {indices : ℕ → ℕ}
    (W : ZeroRootTargetFamily C D T indices) (zero : C.tree.array.IsZero) (q : ℕ) :
    T.actualValue (indices (W.subsequence q)) = 0 := by
  rw [W.target_value q]
  exact zero_subtree_root_value D W.supply W.coupled W.selected W.control W.sources
    W.proxy W.growth W.ratios W.columns (root_subtree_zero zero) C.firstBand_zero q
    ((W.family.test q).workingAnchor : ℂ) (W.anchor_domain q) (W.after_left q) (W.beyond_height q)

/-- Exact eventual zero is recovered from every receding subsequence. The
principal filter keeps exact equality, rather than just convergence to zero. -/
theorem zero_packet_real_separation (D : PacketData C) (zero : C.tree.array.IsZero) :
    ZeroSeparation C := by
  let P := (Packages.separation_zero_root_target_families C D).some
  intro R
  refine ⟨(P.plan R).working, (P.plan R).refines, ?_⟩
  intro T
  have h : Tendsto T.actualValue atTop (Filter.principal ({0} : Set ℂ)) := by
    apply Filter.tendsto_of_subseq_tendsto
    intro indices hind
    let W := (P.targets R T indices hind).some
    refine ⟨W.subsequence, Filter.tendsto_principal.mpr ?_⟩
    exact Filter.Eventually.of_forall (fun q => Set.mem_singleton_iff.mpr (W.target_zero zero q))
  simpa only [Set.mem_singleton_iff] using Filter.tendsto_principal.mp h

/-- Actual real zero and first-leaf alternatives discharge the shared
separation contract, with no further assembly admission.
Source: 03-separation.tex:222–235,1211–1299. -/
theorem packet_real_separation : PacketSeparationTheorem := by
  intro Tag m n k F b C D
  exact ⟨zero_packet_real_separation D, nonzero_packet_leading_separation D⟩

#print axioms Packages.separation_zero_root_target_families
#print axioms root_subtree_zero
#print axioms ZeroRootTargetFamily.target_zero
#print axioms zero_packet_real_separation
#print axioms packet_real_separation

end Hilbert16.Blueprint
