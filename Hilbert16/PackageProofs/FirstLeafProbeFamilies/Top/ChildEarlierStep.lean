import Hilbert16.Blueprint.Controls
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
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.AnnouncedItems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.NativeChildFromEarlier
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ZeroChildUniformUpgrade
import Hilbert16.Retest.PrefixSupport
/-!
# Passing an arbitrary earlier child at positive depth

The finite collection below the child constructs one actual successor.
That same successor supplies its bounded weighted estimate and the exact
uniform earlier-child records on the original parent.
Source: 03-separation.tex:1065–1116,1288–1299,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- The original controlled parent and the already passed smaller children
construct exact records for the current earlier child. -/
theorem probe_native_child_earlier_step
    (ν : Hilbert16.Retest.FlagExponent m) (first : FirstPairedExponent C ν)
    (p : Fin m) (hp : p.val + 1 < m) (positive : 0 < p.val)
    {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (certified : D.uniform_forward_anchors.certified R S)
    {G : CoupledFamily S.family S.evaluation p (exponentCoordinates m ν)}
    (Q : CoupledQuantitativeControl G) (P : SelectedCoupledFamily D.pathSupply G)
    (exact₀ : S.Exact) (history₀ : ∀ i, (P.selected i).history = S.history i)
    (control₀ : ∀ i, (P.selected i).control.far.threshold = Q.far.threshold)
    (joins : ∀ j ∈ R.retainedJoins, j < p)
    (items : ∀ U ∈ firstLeafItemDomains C (exponentCoordinates m ν), closure R.ordinary.larger ⊆ U)
    (announced : probeAnnouncedLabels C (exponentCoordinates m ν) ⊆ R.labels)
    (clock : ∃ e ∈ S.family.threshold.comparisons, e.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (anchor : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset)
    (a : ℝ) (ha : a ∈ earlierChildSet C p
      (exponentCoordinates m ν) (exponentCoordinates m ν p))
    (previous : ∀ t ∈ earlierChildSet C p (exponentCoordinates m ν) a,
      ∃ (R₁ : PacketRequest m n k b)
        (S₁ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₁)
        (H : CoupledFarThreshold G) (Z : ∀ q, EarlierChildUpgrade (P.selected q) t) (K c : ℝ),
        D.uniform_forward_anchors.certified R₁ S₁ ∧ 0 < K ∧ 0 < c ∧
        ∀ q, (Z q).constant = K ∧ (Z q).precision = c ∧
          (Z q).contourHistory = S₁.history q ∧ (Z q).far.threshold = H.threshold ∧
          (Z q).contourLevel = ⟨p.val + 1, hp⟩ ∧
          (∀ j, j ≤ p → (Z q).selected.geometry.epsilon j = S₁.controls.epsilon j) ∧
          ∀ sign j u, j ≤ p → ((Z q).selected.geometry.room sign j).start < u →
            ((S₁.family.test q).geometry.room sign j).start < u →
            ((Z q).selected.geometry.room sign j).good u = ((S₁.family.test q).geometry.room sign j).good u ∧
            ((Z q).selected.geometry.room sign j).collarWidth u =
              ((S₁.family.test q).geometry.room sign j).collarWidth u ∧
            ((Z q).selected.geometry.room sign j).side u = ((S₁.family.test q).geometry.room sign j).side u) :
    ∃ (R₁ : PacketRequest m n k b)
        (S₁ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₁)
        (H : CoupledFarThreshold G) (Z : ∀ q, EarlierChildUpgrade (P.selected q) a) (K c : ℝ),
        D.uniform_forward_anchors.certified R₁ S₁ ∧ 0 < K ∧ 0 < c ∧
        ∀ q, (Z q).constant = K ∧ (Z q).precision = c ∧
          (Z q).contourHistory = S₁.history q ∧ (Z q).far.threshold = H.threshold ∧
          (Z q).contourLevel = ⟨p.val + 1, hp⟩ ∧
          (∀ j, j ≤ p → (Z q).selected.geometry.epsilon j = S₁.controls.epsilon j) ∧
          ∀ sign j u, j ≤ p → ((Z q).selected.geometry.room sign j).start < u →
            ((S₁.family.test q).geometry.room sign j).start < u →
            ((Z q).selected.geometry.room sign j).good u = ((S₁.family.test q).geometry.room sign j).good u ∧
            ((Z q).selected.geometry.room sign j).collarWidth u =
              ((S₁.family.test q).geometry.room sign j).collarWidth u ∧
            ((Z q).selected.geometry.room sign j).side u = ((S₁.family.test q).geometry.room sign j).side u := by
  classical
  let hfin := earlierChildSet_finite C p (exponentCoordinates m ν) a
  let paid : Finset ℝ := hfin.toFinset
  have each (t : {t : ℝ // t ∈ paid}) := previous t.val (hfin.mem_toFinset.mp t.property)
  choose Rold Sold Hold Zold Kold cold certold hKold hcold data using each
  obtain ⟨ε, hε, R₁, shift, S₁, G₁, Q₁, P₁, hshift, href, hext, hjoins,
      hexact, hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset,
      hitems, gap, hconstant, hfar, hP, hloss⟩ :=
    probe_native_child_control_from_earlier ν p hp positive a S certified Q P (Or.inr ha)
      joins items announced clock offset anchor paid
      (fun t ht => (hfin.mem_toFinset.mp ht).2)
      (fun t ht => hfin.mem_toFinset.mpr ht) Rold Sold Hold Zold Kold cold
      (fun t q => ⟨(data t q).1, (data t q).2.1, (data t q).2.2.1, (data t q).2.2.2.1⟩)
      (fun t q => (data t q).2.2.2.2.2.2)
  obtain ⟨H, Z, K, c, hK, hc, hZ⟩ := probe_zero_child_uniform_upgrade ν first hp a ha.2
    Q P exact₀ history₀ control₀ G₁ Q₁ P₁ shift hrel hexact clock hclock
    (offset + shift) hoffset
  exact ⟨R₁, S₁, H, Z, K, c, hcert, hK, hc, hZ⟩

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
