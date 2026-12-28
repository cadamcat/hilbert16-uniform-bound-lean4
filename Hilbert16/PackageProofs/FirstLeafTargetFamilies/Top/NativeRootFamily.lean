import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.AnnouncedItems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.NativeRootFamily
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.RootRequest
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.RootFamilyCoupling
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.RootRequest
import Hilbert16.Retest.PrefixSupport
/-!
# A common root coupling on the certified successor family

The original successor clause reaches the first-band request on the same
paths and lifts with one common anchor shift. The family's quantitative
bounds supply the root coupling before any earlier child is processed.
Source: 03-separation.tex:91–112,1211–1224,1288–1299,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Produce the first-band family with its common control from the original
packet data and the finite item room, retaining the successor's certificates.
Source: 03-separation.tex:91–112,1211–1224,1288–1299,1335–1374. -/
theorem first_leaf_native_root_family (C : PacketCore Tag F n b) (D : PacketData C)
    (ν : Retest.FlagExponent m) (R : PacketRequest m n k b)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (certified : D.uniform_forward_anchors.certified R S)
    (no_joins : R.retainedJoins = ∅)
    (anchored : ∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor)
    (items : ∀ U ∈ firstLeafItemDomains C (exponentCoordinates m ν),
      closure R.ordinary.larger ⊆ U) :
    ∃ (R' : PacketRequest m n k b) (ρ : ℝ)
      (S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R')
      (G : CoupledFamily S'.family S'.evaluation C.firstBand (exponentCoordinates m ν))
      (Q : CoupledQuantitativeControl G),
      0 ≤ ρ ∧ (leafRootRequest F R (exponentCoordinates m ν)).Refines R' ∧
      LaterRequestExtension R R' ∧ OrdinaryRoomFits C R R' ∧
      R'.retainedJoins = ∅ ∧ 2 ≤ R'.collarWindowConstant ∧
      S'.Exact ∧ S'.StartFloor ∧ S.Successor ρ S' ∧
      ExpressionsKept S.family S'.family ∧
      (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
      UniformHorizontalPhase S'.family ∧ D.uniform_forward_anchors.certified R' S' ∧
      S'.GrowthAt (FirstLeafProbeFamilies.probeAnnouncedRootRequest C R (exponentCoordinates m ν))
        D.uniform_forward_anchors.growthBound ∧
      (∀ q, (S'.family.test q).workingAnchor ≤ (S'.family.test q).path.anchor + ρ) ∧
      (∀ U ∈ firstLeafItemDomains C (exponentCoordinates m ν),
        closure R'.ordinary.larger ⊆ U) ∧
      FirstLeafProbeFamilies.probeAnnouncedLabels C (exponentCoordinates m ν) ⊆ R'.labels := by
  classical
  obtain ⟨R', ρ, S', G, Q, hρ, href, hext, hfits, hjoins, hwindow,
    hexact, hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset, hitems⟩ :=
    FirstLeafProbeFamilies.probe_native_root_family C D ν R S certified no_joins anchored items
  obtain ⟨labels, kept, words, uses, weight, eps, cuts, norms, jet, taylor,
    backstep, small, large, requirements⟩ := href
  refine ⟨R', ρ, S', G, Q, hρ, ?_, hext, hfits, hjoins, hwindow,
    hexact, hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset, hitems, ?_⟩
  · exact ⟨fun _ h => labels (Finset.mem_union_left _ h), kept, words, uses, weight, eps,
      cuts, norms, jet, taylor, backstep, small, large, requirements⟩
  · intro l hl
    exact labels (Finset.mem_union_right _ hl)

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
