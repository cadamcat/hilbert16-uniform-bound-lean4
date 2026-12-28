import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.AnnouncedItems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.EarlierOrder
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FirstEarlierStep
import Hilbert16.Retest.PrefixSupport
/-!
# Constructing every earlier first-band upgrade

Increasing induction on the original finite paired earlier support feeds
each actual child's construction with all the smaller upgrades it needs.
All records use the same original parent and retain their actual contours.
Source: 03-separation.tex:1065–1116,1288–1299,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- The original controlled parent constructs all its earlier first-band
records, without a supplied collection of earlier upgrades. -/
theorem probe_native_first_all_earlier
    (ν : Hilbert16.Retest.FlagExponent m) (first : FirstPairedExponent C ν)
    {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (certified : D.uniform_forward_anchors.certified R S) (hp : C.firstBand.val + 1 < m)
    {G : CoupledFamily S.family S.evaluation C.firstBand (exponentCoordinates m ν)}
    (Q : CoupledQuantitativeControl G) (P : SelectedCoupledFamily D.pathSupply G)
    (exact₀ : S.Exact) (history₀ : ∀ i, (P.selected i).history = S.history i)
    (control₀ : ∀ i, (P.selected i).control.far.threshold = Q.far.threshold)
    (joins : ∀ j ∈ R.retainedJoins, j < C.firstBand)
    (hwindow : 2 ≤ R.collarWindowConstant)
    (items : ∀ U ∈ firstLeafItemDomains C (exponentCoordinates m ν), closure R.ordinary.larger ⊆ U)
    (announced : probeAnnouncedLabels C (exponentCoordinates m ν) ⊆ R.labels)
    (clock : ∃ e ∈ S.family.threshold.comparisons, e.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (anchor : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset) :
    ∀ a ∈ earlierChildSet C C.firstBand (exponentCoordinates m ν)
      (exponentCoordinates m ν C.firstBand),
      ∃ (R₁ : PacketRequest m n k b)
        (S₁ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₁)
        (H : CoupledFarThreshold G) (Z : ∀ q, EarlierChildUpgrade (P.selected q) a) (K c : ℝ),
        D.uniform_forward_anchors.certified R₁ S₁ ∧ 0 < K ∧ 0 < c ∧
        ∀ q, (Z q).constant = K ∧ (Z q).precision = c ∧
          (Z q).contourHistory = S₁.history q ∧ (Z q).far.threshold = H.threshold ∧
          (Z q).contourLevel = ⟨C.firstBand.val + 1, hp⟩ ∧
          (∀ j, j ≤ C.firstBand → (Z q).selected.geometry.epsilon j = S₁.controls.epsilon j) ∧
          ∀ sign j u, j ≤ C.firstBand → ((Z q).selected.geometry.room sign j).start < u →
            ((S₁.family.test q).geometry.room sign j).start < u →
            ((Z q).selected.geometry.room sign j).good u = ((S₁.family.test q).geometry.room sign j).good u ∧
            ((Z q).selected.geometry.room sign j).collarWidth u =
              ((S₁.family.test q).geometry.room sign j).collarWidth u ∧
            ((Z q).selected.geometry.room sign j).side u = ((S₁.family.test q).geometry.room sign j).side u := by
  classical
  let hfin := earlierChildSet_finite C C.firstBand (exponentCoordinates m ν)
    (exponentCoordinates m ν C.firstBand)
  let property : ℝ → Prop := fun a =>
    ∃ (R₁ : PacketRequest m n k b)
        (S₁ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₁)
        (H : CoupledFarThreshold G) (Z : ∀ q, EarlierChildUpgrade (P.selected q) a) (K c : ℝ),
        D.uniform_forward_anchors.certified R₁ S₁ ∧ 0 < K ∧ 0 < c ∧
        ∀ q, (Z q).constant = K ∧ (Z q).precision = c ∧
          (Z q).contourHistory = S₁.history q ∧ (Z q).far.threshold = H.threshold ∧
          (Z q).contourLevel = ⟨C.firstBand.val + 1, hp⟩ ∧
          (∀ j, j ≤ C.firstBand → (Z q).selected.geometry.epsilon j = S₁.controls.epsilon j) ∧
          ∀ sign j u, j ≤ C.firstBand → ((Z q).selected.geometry.room sign j).start < u →
            ((S₁.family.test q).geometry.room sign j).start < u →
            ((Z q).selected.geometry.room sign j).good u = ((S₁.family.test q).geometry.room sign j).good u ∧
            ((Z q).selected.geometry.room sign j).collarWidth u =
              ((S₁.family.test q).geometry.room sign j).collarWidth u ∧
            ((Z q).selected.geometry.room sign j).side u = ((S₁.family.test q).geometry.room sign j).side u
  have all : ∀ a ∈ hfin.toFinset, property a :=
    probe_finset_strong_induction (by
      intro a ha below
      have haC := hfin.mem_toFinset.mp ha
      apply probe_native_first_earlier_step ν first S certified hp Q P exact₀ history₀ control₀
        joins hwindow items announced clock offset anchor a haC
      intro t ht
      have htC : t ∈ earlierChildSet C C.firstBand (exponentCoordinates m ν)
          (exponentCoordinates m ν C.firstBand) :=
        ⟨ht.1, Set.mem_Iio.mpr (lt_trans (Set.mem_Iio.mp ht.2) (Set.mem_Iio.mp haC.2))⟩
      exact below t (hfin.mem_toFinset.mpr htC) (Set.mem_Iio.mp ht.2))
  exact fun a ha => all a (hfin.mem_toFinset.mpr ha)

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
