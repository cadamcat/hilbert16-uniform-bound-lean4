import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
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
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.ControlledZeroWeightedCuts
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorForwardReady
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.CommonAllowance
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Control
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Envelope
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Proxies
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Ratios
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Shifted
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Suppression
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.BoundedCutHeights
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CutClockThresholds
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CutSlopeSuppression
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ProxySaturation.BoundedStarts
import Hilbert16.Separation.SourceEnvelopePackage
import Hilbert16.Separation.SourceRatiosPackage
import Hilbert16.Separation.WideRectanglePackage
import Hilbert16.ZeroTargets.AnalyticDepth
import Hilbert16.ZeroTargets.PrelimPackage
/-! # Uniform preceding-transition decay for a coupled zero subtree -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Hilbert16.PackageProofs.FirstLeafTargetFamilies.AnchorShift

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

private theorem zero_proxy_bounded_starts {R : PacketRequest m n k b}
    {p : Fin m} {ell : Space m}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (G : CoupledFamily S.family S.evaluation p ell) (Q : CoupledQuantitativeControl G)
    (source : CoupledSourceEnvelope G) :
    ∃ B : CoupledProxyFamily G, ∃ K : ℝ, ∀ i,
      (B.narrowing i).geometry.commonStart ≤ (S.family.test i).workingAnchor + K := by
  exact PackageProofs.FirstLeafTargetFamilies.leaf_saturated_proxies_with_bounded_starts S G Q source


private theorem zero_upgrade_from_start_allowance {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (source : CoupledSourceEnvelope G)
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (ratios : CoupledSourceRatios G B) (bounded : BoundedSlopeSuppression G B)
    (central : LargeSlopeCentralSuppression G B) (K : ℝ)
    (starts : ∀ i, (B.narrowing i).geometry.commonStart ≤ (A.test i).workingAnchor + K) :
    Nonempty (PrecedingTransitionUpgrade G B) := by
  let d := max 0 K + R.backstep + 1
  have hd : 0 ≤ d := by
    dsimp only [d]
    linarith [le_max_left (0 : ℝ) K, R.backstep_nonnegative]
  have hnarrow (i : ι) : (B.narrowing i).geometry.commonStart <
      (A.test i).workingAnchor + d - R.backstep := by
    dsimp only [d]
    linarith [starts i, le_max_right (0 : ℝ) K]
  have hstart (i : ι) : (B.narrowing i).geometry.commonStart ≤
      ((shiftedFamily A d hd).test i).workingAnchor := by
    change (B.narrowing i).geometry.commonStart ≤ (A.test i).workingAnchor + d
    linarith [hnarrow i, R.backstep_nonnegative]
  obtain ⟨upgrade⟩ := Packages.separation_wide_rectangle_upgrade_proof (shiftedCoupled G d hd)
    (shiftedControl G d hd Q) (shiftedEnvelope G d hd source)
    (shiftedProxies G d hd B hnarrow) (shiftedGrowth G d hd B growth hnarrow)
    (shiftedRatios G d hd B hnarrow ratios) (shiftedBounded G d hd B hnarrow bounded)
    (shiftedCentral G d hd B hnarrow central) hstart
    (preceding_free_rules (shiftedFamily A d hd) p)
  exact ⟨upgradeToOriginal G d hd B hnarrow upgrade⟩

/-- A selected noninitial zero subtree has a preceding-transition upgrade on
one common proxy family. The preliminary real constants may vary by member
and order. The weighted cuts and the two slope estimates use the common
source bounds and a uniform starting allowance.
Source: 03-separation.tex:799–899,959–1058,1335–1407. -/
theorem controlled_zero_subtree_preceding_upgrade {R : PacketRequest m n k b}
    {p : Fin m} {ell : Space m}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (G : CoupledFamily S.family S.evaluation p ell)
    (Q : CoupledQuantitativeControl G) (selection : SelectedCoupledFamily D.pathSupply G)
    (hp : 0 < p.val) (zero : CoupledSubtreeZero C p ell)
    (clock : ∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (offset : ℝ)
    (anchor : ∀ i, (S.family.test i).workingAnchor ≤ (S.family.test i).path.anchor + offset) :
    ∃ (B : CoupledProxyFamily G) (_ : PrecedingTransitionUpgrade G B) (K : ℝ),
      0 ≤ K ∧ ∀ i, (B.narrowing i).geometry.commonStart ≤ (S.family.test i).workingAnchor + K := by
  obtain ⟨source⟩ := Packages.separation_source_envelope_proof G Q
  obtain ⟨B, Kstart, starts⟩ := zero_proxy_bounded_starts S G Q source
  obtain ⟨_, ⟨growth⟩⟩ := coupled_growth_propagation_proof G Q B
  obtain ⟨ratios⟩ := Packages.separation_source_ratios_proof G Q source B growth
  have prelim :=
    Packages.separation_zero_subtree_preliminary_proof D D.pathSupply G selection Q B zero
  obtain ⟨K, left, C₀, hK, hC₀, hleft, hbound⟩ :=
    controlled_bounded_weighted_cuts Q hp B growth ratios prelim Kstart starts
  obtain ⟨L, _, gap⟩ := leaf_bounded_cut_reference_gap B growth hp K hK left
    (fun i => (hleft i).2.2.1) (fun i => (hleft i).2.1)
  have nonempty (i : ℕ) : (leftProxyHeights B i (left i)).Nonempty := (hleft i).2.2.2.2.2.1
  have central_fraction := fun ρ hρ =>
    leaf_central_cut_height_threshold B ratios left nonempty L gap offset anchor clock ρ hρ
  obtain ⟨⟨bounded⟩, ⟨central⟩⟩ := leaf_suppression_from_bounded_cuts B growth ratios hp
    left C₀ L hC₀ (fun i => (hleft i).2.2.1) nonempty hbound gap central_fraction offset anchor clock
  have bounds (i : ℕ) : (B.narrowing i).geometry.commonStart ≤ (S.family.test i).workingAnchor + K :=
    (hleft i).2.2.2.1.le.trans (hleft i).2.1
  obtain ⟨U⟩ := zero_upgrade_from_start_allowance G Q source B growth ratios bounded central K bounds
  exact ⟨B, U, K, hK, bounds⟩

#print axioms controlled_zero_subtree_preceding_upgrade

end Hilbert16.InversePackets.DatumEstimates
