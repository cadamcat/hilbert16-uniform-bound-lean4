import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.WideUpgrade
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildZeroBounded
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CutClockThresholds
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CutSlopeSuppression
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedUniformUpgrades
import Hilbert16.Retest.PrefixSupport
/-!
# Upgrading the actual earlier-child coupling

The bounded cuts, both suppression regimes and the preceding upgrade use
one proxy on the given successor. Exact restriction then gives the parent
records needed by the finite earlier-child construction.
Source: 03-separation.tex:807–817,959–1058,1288–1299,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- An arbitrary actual earlier child supplies common decay constants and
one parent threshold, preserving its exact controlled contour geometry. -/
theorem leaf_controlled_child_upgrade (ν : Hilbert16.Retest.FlagExponent m)
    (first : FirstPairedExponent C ν) {R R₁ : PacketRequest m n k b}
    {p : Fin m} {hp : p.val + 1 < m} {a : ℝ}
    {S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R}
    {S₁ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₁}
    {G : CoupledFamily S.family S.evaluation p (exponentCoordinates m ν)}
    (Q : CoupledQuantitativeControl G) (P : SelectedCoupledFamily D.pathSupply G)
    (exact₀ : S.Exact) (history₀ : ∀ q, (P.selected q).history = S.history q)
    (control₀ : ∀ q, (P.selected q).control.far.threshold = Q.far.threshold)
    (G₁ : CoupledFamily S₁.family S₁.evaluation ⟨p.val + 1, hp⟩
      (Function.update (exponentCoordinates m ν) p a))
    (Q₁ : CoupledQuantitativeControl G₁) (P₁ : SelectedCoupledFamily D.pathSupply G₁)
    (earlier : a < exponentCoordinates m ν p)
    (shift : ℝ) (successor : S.Successor shift S₁) (exact₁ : S₁.Exact)
    (clock₀ : ∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (clock₁ : ∃ t ∈ S₁.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (offset : ℝ)
    (anchor : ∀ q, (S₁.family.test q).workingAnchor ≤ (S₁.family.test q).path.anchor + offset) :
    ∃ (H : CoupledFarThreshold G) (Z : ∀ q, EarlierChildUpgrade (P.selected q) a)
      (K c : ℝ),
      (∀ q, (Z q).constant = K ∧ (Z q).precision = c ∧
        (Z q).contourHistory = S₁.history q ∧ (Z q).far.threshold = H.threshold) ∧
      (∀ q, (Z q).contourLevel = ⟨p.val + 1, hp⟩ ∧
        (∀ j, j ≤ p → (Z q).selected.geometry.epsilon j = S₁.controls.epsilon j) ∧
        ∀ sign j u, j ≤ p → ((Z q).selected.geometry.room sign j).start < u →
          ((S₁.family.test q).geometry.room sign j).start < u →
          ((Z q).selected.geometry.room sign j).good u = ((S₁.family.test q).geometry.room sign j).good u ∧
          ((Z q).selected.geometry.room sign j).collarWidth u =
            ((S₁.family.test q).geometry.room sign j).collarWidth u ∧
          ((Z q).selected.geometry.room sign j).side u = ((S₁.family.test q).geometry.room sign j).side u) := by
  obtain ⟨source, B, raw, growth, ratios, zero, preliminary, Mcut, left, C₀, L,
      hMcut, hC₀, hL, hleft, hbound, hgap, _⟩ :=
    leaf_zero_child_bounded D ν first S₁ p hp a earlier G₁ P₁ Q₁
  have central_fraction := fun ρ hρ => leaf_central_cut_height_threshold B ratios left
    (fun q => (hleft q).2.2.2.2.2.1) L hgap offset anchor clock₁ ρ hρ
  obtain ⟨⟨bounded⟩, ⟨central⟩⟩ := leaf_suppression_from_bounded_cuts B growth ratios
    (Nat.succ_pos p.val) left C₀ L hC₀ (fun q => (hleft q).2.2.1)
    (fun q => (hleft q).2.2.2.2.2.1) hbound hgap central_fraction offset anchor clock₁
  have starts (q : ℕ) : (B.narrowing q).geometry.commonStart ≤
      (S₁.family.test q).workingAnchor + Mcut :=
    (hleft q).2.2.2.1.le.trans (hleft q).2.1
  obtain ⟨U⟩ := AnchorShift.upgrade_from_start_allowance G₁ Q₁ source B growth ratios
    bounded central Mcut starts
  obtain ⟨H, Z, hZ⟩ := leaf_selected_uniform_upgrades_controlled Q P exact₀ history₀ control₀
    G₁ Q₁ P₁ B U shift successor exact₁ zero clock₀ offset Mcut anchor starts
  exact ⟨H, Z, U.constant, U.precision,
    (fun q => ⟨(hZ q).1, (hZ q).2.1, (hZ q).2.2.1, (hZ q).2.2.2.1⟩),
    (fun q => (hZ q).2.2.2.2)⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
