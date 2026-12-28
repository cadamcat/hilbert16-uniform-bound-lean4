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
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FiniteIncreasingInduction
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeEarlierUpgrade
import Hilbert16.Retest.PrefixSupport
/-!
# Constructing every earlier first-coordinate upgrade

Increasing induction over the original finite paired support supplies the
complete earlier collection. Every step constructs its own joint successor
from the already proved collection, on the same original parent.
Source: 03-separation.tex:1065–1116,1288–1299,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- All original earlier children have controlled upgrades, with no
assumption that an earlier collection has already been selected. -/
theorem leaf_native_first_earlier_upgrades {R : PacketRequest m n k b}
    (ν : Hilbert16.Retest.FlagExponent m) (first : FirstPairedExponent C ν) (hp : C.firstBand.val + 1 < m)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (certified : D.uniform_forward_anchors.certified R S)
    {G : CoupledFamily S.family S.evaluation C.firstBand (exponentCoordinates m ν)}
    (Q : CoupledQuantitativeControl G) (P : SelectedCoupledFamily D.pathSupply G)
    (exact₀ : S.Exact) (history₀ : ∀ q, (P.selected q).history = S.history q)
    (control₀ : ∀ q, (P.selected q).control.far.threshold = Q.far.threshold)
    (joins : ∀ j ∈ R.retainedJoins, j < C.firstBand)
    (items : SelectedLeafItems C (exponentCoordinates m ν) R)
    (clock : ∃ e ∈ S.family.threshold.comparisons, e.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (anchor : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset)
    (hwindow : 2 ≤ R.collarWindowConstant) :
    ∀ a ∈ earlierChildSet C C.firstBand (exponentCoordinates m ν) (exponentCoordinates m ν C.firstBand),
    ∃ (R₁ : PacketRequest m n k b)
      (S₁ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₁)
      (H : CoupledFarThreshold G) (Z : ∀ q, EarlierChildUpgrade (P.selected q) a) (K c : ℝ),
      (∀ q, (Z q).constant = K ∧ (Z q).precision = c ∧
        (Z q).contourHistory = S₁.history q ∧ (Z q).far.threshold = H.threshold) ∧
      (∀ q, (Z q).contourLevel = ⟨C.firstBand.val + 1, hp⟩ ∧
        (∀ j, j ≤ C.firstBand → (Z q).selected.geometry.epsilon j = S₁.controls.epsilon j) ∧
        ∀ sign j u, j ≤ C.firstBand → ((Z q).selected.geometry.room sign j).start < u →
          ((S₁.family.test q).geometry.room sign j).start < u →
          ((Z q).selected.geometry.room sign j).good u = ((S₁.family.test q).geometry.room sign j).good u ∧
          ((Z q).selected.geometry.room sign j).collarWidth u =
            ((S₁.family.test q).geometry.room sign j).collarWidth u ∧
          ((Z q).selected.geometry.room sign j).side u = ((S₁.family.test q).geometry.room sign j).side u) := by
  classical
  let Good (a : ℝ) : Prop :=
    ∃ (R₁ : PacketRequest m n k b)
      (S₁ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₁)
      (H : CoupledFarThreshold G) (Z : ∀ q, EarlierChildUpgrade (P.selected q) a) (K c : ℝ),
      (∀ q, (Z q).constant = K ∧ (Z q).precision = c ∧
        (Z q).contourHistory = S₁.history q ∧ (Z q).far.threshold = H.threshold) ∧
      (∀ q, (Z q).contourLevel = ⟨C.firstBand.val + 1, hp⟩ ∧
        (∀ j, j ≤ C.firstBand → (Z q).selected.geometry.epsilon j = S₁.controls.epsilon j) ∧
        ∀ sign j u, j ≤ C.firstBand → ((Z q).selected.geometry.room sign j).start < u →
          ((S₁.family.test q).geometry.room sign j).start < u →
          ((Z q).selected.geometry.room sign j).good u = ((S₁.family.test q).geometry.room sign j).good u ∧
          ((Z q).selected.geometry.room sign j).collarWidth u =
            ((S₁.family.test q).geometry.room sign j).collarWidth u ∧
          ((Z q).selected.geometry.room sign j).side u = ((S₁.family.test q).geometry.room sign j).side u)
  have finite := earlierChildSet_finite C C.firstBand (exponentCoordinates m ν)
    (exponentCoordinates m ν C.firstBand)
  have all : ∀ a ∈ finite.toFinset, Good a := by
    apply leaf_finite_increasing_induction
    intro a ha below
    have ha' := finite.mem_toFinset.mp ha
    have finite_a := earlierChildSet_finite C C.firstBand (exponentCoordinates m ν) a
    let paid := finite_a.toFinset
    have supplied : ∀ t : {t : ℝ // t ∈ paid}, Good t.val := by
      intro t
      have ht := finite_a.mem_toFinset.mp t.property
      have hta : t.val < a := ht.2
      have haroot : a < exponentCoordinates m ν C.firstBand := ha'.2
      exact below t.val (finite.mem_toFinset.mpr ⟨ht.1, hta.trans haroot⟩) hta
    choose R₁ S₁ H₁ Z K c data geometry using supplied
    exact leaf_native_earlier_upgrade_from_earlier ν first hp a S certified Q P
      exact₀ history₀ control₀ ha' joins items clock offset anchor hwindow
      paid (fun t ht => (finite_a.mem_toFinset.mp ht).2)
      (fun t ht => finite_a.mem_toFinset.mpr ht) R₁ S₁ H₁ Z K c data
      (fun t q => (geometry t q).2.2)
  exact fun a ha => all a (finite.mem_toFinset.mpr ha)

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
