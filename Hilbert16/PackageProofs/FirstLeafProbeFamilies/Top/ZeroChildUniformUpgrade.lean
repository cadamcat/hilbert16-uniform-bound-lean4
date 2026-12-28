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
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.AnchorShift.WideUpgrade
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildZeroBounded
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CutClockThresholds
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CutSlopeSuppression
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SelectedUniformUpgrades
import Hilbert16.Retest.PrefixSupport
/-!
# Uniform earlier-child records from the actual successor coupling

The arbitrary zero child retains the same coupled family, proxy choice,
weighted cuts and suppression estimates through the preceding upgrade.
The original parent's clock supplies one far threshold for every member.
Source: 03-separation.tex:799–899,901–907,1288–1299,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- An arbitrary earlier child supplies exact uniform upgrade records on
its original parent, using the same given successor family throughout. -/
theorem probe_zero_child_uniform_upgrade
    (ν : Hilbert16.Retest.FlagExponent m) (first : FirstPairedExponent C ν)
    {R R₁ : PacketRequest m n k b} {p : Fin m} (hp : p.val + 1 < m)
    (a : ℝ) (earlier : a < exponentCoordinates m ν p)
    {S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R}
    {S₁ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₁}
    {G : CoupledFamily S.family S.evaluation p (exponentCoordinates m ν)}
    (Q : CoupledQuantitativeControl G) (P : SelectedCoupledFamily D.pathSupply G)
    (exact₀ : S.Exact) (history₀ : ∀ i, (P.selected i).history = S.history i)
    (control₀ : ∀ i, (P.selected i).control.far.threshold = Q.far.threshold)
    (G₁ : CoupledFamily S₁.family S₁.evaluation ⟨p.val + 1, hp⟩
      (Function.update (exponentCoordinates m ν) p a))
    (Q₁ : CoupledQuantitativeControl G₁) (P₁ : SelectedCoupledFamily D.pathSupply G₁)
    (shift : ℝ) (successor : S.Successor shift S₁) (exact₁ : S₁.Exact)
    (clock : ∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (clock₁ : ∃ t ∈ S₁.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (offset : ℝ)
    (anchor : ∀ i, (S₁.family.test i).workingAnchor ≤ (S₁.family.test i).path.anchor + offset) :
    ∃ (H : CoupledFarThreshold G) (Z : ∀ i, EarlierChildUpgrade (P.selected i) a) (K c : ℝ),
      0 < K ∧ 0 < c ∧
      ∀ i, (Z i).constant = K ∧ (Z i).precision = c ∧
        (Z i).contourHistory = S₁.history i ∧ (Z i).far.threshold = H.threshold ∧
        (Z i).contourLevel = ⟨p.val + 1, hp⟩ ∧
        (∀ j, j ≤ p → (Z i).selected.geometry.epsilon j = S₁.controls.epsilon j) ∧
        ∀ sign j u, j ≤ p → ((Z i).selected.geometry.room sign j).start < u →
          ((S₁.family.test i).geometry.room sign j).start < u →
          ((Z i).selected.geometry.room sign j).good u = ((S₁.family.test i).geometry.room sign j).good u ∧
          ((Z i).selected.geometry.room sign j).collarWidth u =
            ((S₁.family.test i).geometry.room sign j).collarWidth u ∧
          ((Z i).selected.geometry.room sign j).side u = ((S₁.family.test i).geometry.room sign j).side u := by
  obtain ⟨source, B, raw, growth, ratios, zero, preliminary,
      Mcut, left, C₀, L, hMcut, hC₀, hL, hleft, hbound, hgap, hfrac⟩ :=
    probe_zero_child_bounded D ν first S₁ p hp a earlier G₁ P₁ Q₁
  have centralCuts (ρ : ℝ) (hρ : 0 < ρ) :=
    probe_central_cut_height_threshold B ratios left
      (fun i => (hleft i).2.2.2.2.2.1) L hgap offset anchor clock₁ ρ hρ
  obtain ⟨⟨bounded⟩, ⟨central⟩⟩ := probe_suppression_from_bounded_cuts B growth ratios
    (Nat.succ_pos p.val) left C₀ L hC₀ (fun i => (hleft i).2.2.1)
    (fun i => (hleft i).2.2.2.2.2.1) hbound hgap centralCuts offset anchor clock₁
  have starts (i : ℕ) : (B.narrowing i).geometry.commonStart ≤
      (S₁.family.test i).workingAnchor + Mcut :=
    (hleft i).2.2.2.1.le.trans (hleft i).2.1
  obtain ⟨U⟩ := AnchorShift.upgrade_from_start_allowance G₁ Q₁ source B growth ratios
    bounded central Mcut starts
  obtain ⟨H, Z, hZ⟩ := probe_selected_uniform_upgrades_controlled Q P exact₀ history₀ control₀
    G₁ Q₁ P₁ B U shift successor exact₁ zero clock offset Mcut anchor starts
  exact ⟨H, Z, U.constant, U.precision, U.constant_positive, U.precision_positive, hZ⟩

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
