import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ControlledChildUpgrade
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeFirstFromEarlier
import Hilbert16.Retest.PrefixSupport
/-!
# The first-coordinate earlier-child step

A complete collection below an arbitrary earlier exponent supplies the
actual next coupling. That same coupling is upgraded and restricted back
to the original parent, with the uniform data needed by the next step.
Source: 03-separation.tex:1065–1116,1288–1299,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- The finite earlier collection produces an upgrade for the actual child;
no independently chosen next family is used. -/
theorem leaf_native_earlier_upgrade_from_earlier {R : PacketRequest m n k b}
    (ν : Hilbert16.Retest.FlagExponent m) (first : FirstPairedExponent C ν) (hp : C.firstBand.val + 1 < m) (a : ℝ)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (certified : D.uniform_forward_anchors.certified R S)
    {G : CoupledFamily S.family S.evaluation C.firstBand (exponentCoordinates m ν)}
    (Q : CoupledQuantitativeControl G) (P : SelectedCoupledFamily D.pathSupply G)
    (exact₀ : S.Exact) (history₀ : ∀ q, (P.selected q).history = S.history q)
    (control₀ : ∀ q, (P.selected q).control.far.threshold = Q.far.threshold)
    (ha : a ∈ earlierChildSet C C.firstBand (exponentCoordinates m ν) ((exponentCoordinates m ν) C.firstBand))
    (joins : ∀ j ∈ R.retainedJoins, j < C.firstBand)
    (items : SelectedLeafItems C (exponentCoordinates m ν) R)
    (clock : ∃ e ∈ S.family.threshold.comparisons, e.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (anchor : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset)
    (hwindow : 2 ≤ R.collarWindowConstant)
    (paid : Finset ℝ) (below : ∀ t ∈ paid, t < a)
    (covers : ∀ t ∈ earlierChildSet C C.firstBand (exponentCoordinates m ν) a, t ∈ paid)
    (R₁ : {t : ℝ // t ∈ paid} → PacketRequest m n k b)
    (S₁ : ∀ t, SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant (R₁ t))
    (H₁ : ∀ t : {t : ℝ // t ∈ paid}, CoupledFarThreshold G)
    (Z : ∀ (t : {t : ℝ // t ∈ paid}) q, EarlierChildUpgrade (P.selected q) t.val)
    (K c : {t : ℝ // t ∈ paid} → ℝ)
    (data : ∀ t q, (Z t q).constant = K t ∧ (Z t q).precision = c t ∧
      (Z t q).contourHistory = (S₁ t).history q ∧ (Z t q).far.threshold = (H₁ t).threshold)
    (rooms : ∀ t q sign j u, j ≤ C.firstBand → ((Z t q).selected.geometry.room sign j).start < u →
      (((S₁ t).family.test q).geometry.room sign j).start < u →
      ((Z t q).selected.geometry.room sign j).good u = (((S₁ t).family.test q).geometry.room sign j).good u ∧
      ((Z t q).selected.geometry.room sign j).collarWidth u = (((S₁ t).family.test q).geometry.room sign j).collarWidth u ∧
      ((Z t q).selected.geometry.room sign j).side u = (((S₁ t).family.test q).geometry.room sign j).side u) :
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
  obtain ⟨ε, hε, R', shift, S', G', Q', P', hshift, href, hext, hjoins,
      hexact, hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset,
      hitems, gap, hconstant, hfar, hP, hloss, hsource⟩ :=
    leaf_native_first_control_from_earlier ν hp a S certified Q P (Or.inr ha)
      joins items clock offset anchor hwindow paid below covers R₁ S₁ H₁ Z K c data rooms
  obtain ⟨H, Z, K, c, hdata, hgeometry⟩ := leaf_controlled_child_upgrade ν first
    Q P exact₀ history₀ control₀ G' Q' P' ha.2 shift hrel hexact clock hclock
    (offset + shift) hoffset
  exact ⟨R', S', H, Z, K, c, hdata, hgeometry⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
