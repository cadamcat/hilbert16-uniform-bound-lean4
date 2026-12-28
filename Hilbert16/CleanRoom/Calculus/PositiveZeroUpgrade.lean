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
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.ControlledZeroUpgrade
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.ControlledZeroWeightedCuts
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Control
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Envelope
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Proxies
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Ratios
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Shifted
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Suppression
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.BoundedCutHeights
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CutClockThresholds
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CutSlopeSuppression
import Hilbert16.Separation.SourceEnvelopePackage
import Hilbert16.Separation.SourceRatiosPackage
import Hilbert16.Separation.WideRectanglePackage
import Hilbert16.ZeroTargets.AnalyticDepth
import Hilbert16.ZeroTargets.PrelimPackage
/-! # The preceding-transition upgrade of a zero subtree on any coupled family

The upgrade of a coupled zero subtree reads, of the family it runs on, only its coupled data with their quantitative
control, the selection of its members as coupled prefixes of some path supply (for the preliminary real estimates on
their continuations), the readiness of its numerical thresholds within one offset after the working anchors (for the
starts of the holomorphic proxies), and an anchor clock with an anchor offset (for the placement of the central cuts).
It does not read which supply the histories come from. This is the composition of the separation argument at one
noninitial level, stated with these inputs as hypotheses.
Source: `03-separation.tex:799–899,959–1058,1211–1287,1335–1407`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Hilbert16.PackageProofs.FirstLeafTargetFamilies.AnchorShift Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Holomorphic proxies whose rooms start within one allowance of the working anchors, when the numerical thresholds
of the family are ready within one offset after its anchors. Source: `03-separation.tex:799–899,1335–1354`. -/
theorem proxies_with_bounded_starts {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
    (G : CoupledFamily A E p ell) (Q : CoupledQuantitativeControl G) (source : CoupledSourceEnvelope G)
    (forwardReady : ∀ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) →
      ∃ offset : ℝ, 0 ≤ offset ∧ ∀ i u, (A.test i).workingAnchor + offset ≤ u → H.Ready (A.test i).path u) :
    ∃ B : CoupledProxyFamily G, ∃ K : ℝ, ∀ i,
      (B.narrowing i).geometry.commonStart ≤ (A.test i).workingAnchor + K := by
  obtain ⟨P⟩ := Hilbert16.Blueprint.coupled_holomorphic_proxies_proof G Q source
  obtain ⟨offset, hoffset, ready⟩ := forwardReady P.far.threshold P.far.expressions
  refine ⟨P, offset + 2, fun q => ?_⟩
  have hcs := (A.test q).commonStart_lt_workingAnchor
  have hmem := P.full_forward q ((A.test q).workingAnchor + offset + 1) (by linarith)
    (fun u hu => ready q u (by linarith)) ((A.test q).workingAnchor + offset + 2) (by linarith)
  obtain ⟨sign, j, _, hroom, _⟩ := hmem
  have hstart : (P.narrowing q).geometry.commonStart < (A.test q).workingAnchor + offset + 2 := by
    simpa only [(P.narrowing q).geometry.common_start, Complex.ofReal_re] using hroom.1
  linarith

/-- The upgrade from bounded proxy starts. Source: `03-separation.tex:959–1058,1396–1407`. -/
theorem upgrade_from_start_allowance {R : PacketRequest m n k b} {ι : Type}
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

/-- A noninitial coupled zero subtree on any family whose members are selected coupled prefixes of a path supply has a
preceding-transition upgrade on one common proxy family, once the numerical thresholds of the family are ready within
one offset after its anchors and the family lists the anchor clock with an anchor offset.
Source: `03-separation.tex:799–899,959–1058,1211–1287,1335–1407`. -/
theorem zero_subtree_preceding_upgrade_of_family {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} (V : PacketPathSupply C D)
    (G : CoupledFamily A E p ell) (Q : CoupledQuantitativeControl G) (selection : SelectedCoupledFamily V G)
    (hp : 0 < p.val) (zero : CoupledSubtreeZero C p ell)
    (forwardReady : ∀ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) →
      ∃ offset : ℝ, 0 ≤ offset ∧ ∀ i u, (A.test i).workingAnchor + offset ≤ u → H.Ready (A.test i).path u)
    (clock : ∃ t ∈ A.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (anchor : ∀ i, (A.test i).workingAnchor ≤ (A.test i).path.anchor + offset) :
    ∃ (B : CoupledProxyFamily G) (_ : PrecedingTransitionUpgrade G B) (K : ℝ),
      0 ≤ K ∧ ∀ i, (B.narrowing i).geometry.commonStart ≤ (A.test i).workingAnchor + K := by
  obtain ⟨source⟩ := Packages.separation_source_envelope_proof G Q
  obtain ⟨B, Kstart, starts⟩ := proxies_with_bounded_starts G Q source forwardReady
  obtain ⟨_, ⟨growth⟩⟩ := coupled_growth_propagation_proof G Q B
  obtain ⟨ratios⟩ := Packages.separation_source_ratios_proof G Q source B growth
  have prelim := Packages.separation_zero_subtree_preliminary_proof D V G selection Q B zero
  obtain ⟨K, left, C₀, hK, hC₀, hleft, hbound⟩ :=
    controlled_bounded_weighted_cuts Q hp B growth ratios prelim Kstart starts
  obtain ⟨L, _, gap⟩ := leaf_bounded_cut_reference_gap B growth hp K hK left
    (fun i => (hleft i).2.2.1) (fun i => (hleft i).2.1)
  have nonempty (i : ι) : (leftProxyHeights B i (left i)).Nonempty := (hleft i).2.2.2.2.2.1
  have central_fraction := fun ρ hρ =>
    leaf_central_cut_height_threshold B ratios left nonempty L gap offset anchor clock ρ hρ
  obtain ⟨⟨bounded⟩, ⟨central⟩⟩ := leaf_suppression_from_bounded_cuts B growth ratios hp
    left C₀ L hC₀ (fun i => (hleft i).2.2.1) nonempty hbound gap central_fraction offset anchor clock
  have bounds (i : ι) : (B.narrowing i).geometry.commonStart ≤ (A.test i).workingAnchor + K :=
    (hleft i).2.2.2.1.le.trans (hleft i).2.1
  obtain ⟨U⟩ := upgrade_from_start_allowance G Q source B growth ratios bounded central K bounds
  exact ⟨B, U, K, hK, bounds⟩

#print axioms proxies_with_bounded_starts
#print axioms upgrade_from_start_allowance
#print axioms zero_subtree_preceding_upgrade_of_family

end Hilbert16.CleanRoom
