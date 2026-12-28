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
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.RootFamilyCoupling
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.RootFamilyUniform
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.RootRequest
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RootTargets.RootControl
import Hilbert16.RootTargets.RootRequest
/-!
# A common root coupling on the certified successor family

The original successor clause reaches the first-band request on the same
paths and lifts with one common anchor shift. The family's quantitative
bounds supply the root coupling before any earlier child is processed.
Source: 03-separation.tex:91–112,1211–1224,1288–1299,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Produce the first-band family with its common control from the original
packet data and the finite item room, retaining the successor's certificates.
Source: 03-separation.tex:91–112,1211–1224,1288–1299,1335–1374. -/
theorem probe_native_root_family (C : PacketCore Tag F n b) (D : PacketData C)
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
      0 ≤ ρ ∧ (probeAnnouncedRootRequest C R (exponentCoordinates m ν)).Refines R' ∧
      LaterRequestExtension R R' ∧ OrdinaryRoomFits C R R' ∧
      R'.retainedJoins = ∅ ∧ 2 ≤ R'.collarWindowConstant ∧
      S'.Exact ∧ S'.StartFloor ∧ S.Successor ρ S' ∧
      ExpressionsKept S.family S'.family ∧
      (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
      UniformHorizontalPhase S'.family ∧ D.uniform_forward_anchors.certified R' S' ∧
      S'.GrowthAt (probeAnnouncedRootRequest C R (exponentCoordinates m ν))
        D.uniform_forward_anchors.growthBound ∧
      (∀ q, (S'.family.test q).workingAnchor ≤ (S'.family.test q).path.anchor + ρ) ∧
      ∀ U ∈ firstLeafItemDomains C (exponentCoordinates m ν),
        closure R'.ordinary.larger ⊆ U := by
  classical
  let ell := exponentCoordinates m ν
  let root := probeAnnouncedRootRequest C R ell
  obtain ⟨R', href, hext, hfits, hjoins, hwindow, ρ, hρ, _, family⟩ :=
    D.uniform_forward_anchors.forward_families.successors R S certified root
      (probeAnnouncedRootRequest_extension C R ell) (HeldDemandsKept.of_joinless no_joins) rfl
      (probeAnnouncedRootRequest_roomFits C R ell items)
      (probeRootRequest_backgroundFits (C := C) R ell)
  obtain ⟨S', hexact, hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth⟩ := family ρ le_rfl
  have hoffset : ∀ q, (S'.family.test q).workingAnchor ≤ (S'.family.test q).path.anchor + ρ := by
    intro q
    have hpath := (hrel q).1.2.2.2.2.1
    linarith [(hrel q).2.1, anchored q]
  rcases href with ⟨hlabels, hretained, hderivs, huses, hweight, hepsilon,
    htransitions, hnorms, hjets, htaylor, hback, hsmall, hlarge, hrequirements⟩
  have hlabel : ∀ sign, (sign, PacketLabel.root m) ∈ R'.labels := fun sign =>
    hlabels (Finset.mem_union_left _ (Finset.mem_union_right _ (Hilbert16.RootTargets.rootLabels_mem m sign)))
  have hzero : [] ∈ R'.derivatives := hderivs (Finset.mem_union_right _
    (Hilbert16.RootTargets.rootDerivativeWords_zeroth (n + k)))
  have hfirst : ∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ R'.derivatives := fun slot =>
    hderivs (Finset.mem_union_right _ (Hilbert16.RootTargets.rootDerivativeWords_first (n + k) slot))
  have hleading : Hilbert16.RootTargets.leadingSideWeight F ≤ R'.minimumSideWeight :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hweight)
  have hell : 2 + ∑ j, |ell j| ≤ R'.minimumSideWeight :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hweight)
  have hjet : 2 ≤ R'.jetOrder := (le_max_right _ _).trans hjets
  obtain ⟨B', ⟨U⟩⟩ := probe_first_band_uniform S' hlabel hzero hfirst hleading hjet hclock
    ⟨ρ, hoffset⟩
  obtain ⟨G, _, ⟨Q⟩⟩ := probe_root_family_coupling S' B' U hell
  refine ⟨R', ρ, S', G, Q, hρ, ?_, hext, hfits, hjoins.trans no_joins,
    (le_max_right _ _).trans hwindow, hexact, hfloor, hrel, hexpr, hclock, hphase,
    hcert, hgrowth, hoffset, ?_⟩
  · exact ⟨hlabels, hretained, hderivs, huses, hweight, hepsilon, htransitions,
      hnorms, hjets, htaylor, hback, hsmall, hlarge, hrequirements⟩
  · intro U hU
    exact (closure_mono hlarge).trans (items U hU)

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
