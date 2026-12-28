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
import Hilbert16.CleanRoom.Calculus.NumberBoundedSlopePackage
import Hilbert16.CleanRoom.Calculus.NumberExplicitRatios
import Hilbert16.CleanRoom.Calculus.NumberLeafSuppression
import Hilbert16.CleanRoom.Calculus.NumberRectangleUpgrades
import Hilbert16.CleanRoom.Calculus.NumberSlopeSourceRatios
import Hilbert16.CleanRoom.Calculus.PositiveZeroUpgrade
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.ControlledZeroUpgrade
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.ControlledZeroWeightedCuts
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorForwardReady
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Control
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Envelope
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Proxies
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Shifted
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Suppression
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.BoundedCutHeights
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CutClockThresholds
import Hilbert16.Separation.SourceEnvelopePackage
import Hilbert16.ZeroTargets.AnalyticDepth
import Hilbert16.ZeroTargets.PrelimPackage
/-! # The preceding-transition upgrade of a selected zero subtree with its precision displayed

The bounded-slope suppression with displayed rates under a common anchor shift (`shiftedExplicitBounded`), the upgrade
from a start allowance with its precision displayed, and the upgrade of a selected noninitial zero subtree whose
precision is the number `zeroUpgradeRate` of the source precision, a common lower bound of the angles, the proxies'
comparison constant, a speed number, a lower bound of the positive coefficients, the sum of their absolute values and
the sum of the angle bounds of the quantitative control. Source: `03-separation.tex:799–899,959–1058,1335–1407`. -/

set_option autoImplicit false

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Hilbert16.PackageProofs.FirstLeafTargetFamilies.AnchorShift Hilbert16.InversePackets.DatumEstimates
open scoped BigOperators

namespace Hilbert16.CleanRoom

/-- The precision of the upgrade of a zero subtree, from the source precision `σ`, a lower bound `e` of the angles, the
proxies' comparison constant, a speed number `N`, a lower bound `acoef` of the positive coefficients, the sum `Sall` of
the absolute coefficients and the sum `εs` of the angle bounds. -/
noncomputable def zeroUpgradeRate (m : ℕ) (σ e comparison N acoef Sall εs : ℝ) : ℝ :=
  upgradeRate m σ e (min 1 (largeSlopeSourceFactor N comparison (1 / 4) acoef Sall) / 2) 1
    (fun _ high => σ * boundedCentralSlopeFactor σ comparison (1 / 4) high εs e /
      (4 * sourceRatioComparison comparison))
    (fun M => σ * boundedSlopeFactor σ comparison (1 / 4) M εs e / (4 * sourceRatioComparison comparison))

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Bounded-slope suppression with displayed rates beyond the old anchors holds beyond every later anchor, with the same
rates. -/
def shiftedExplicitBounded {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} (G : CoupledFamily A E p ell) (d : ℝ) (hd : 0 ≤ d)
    (B : CoupledProxyFamily G)
    (hnarrow : ∀ i, (B.narrowing i).geometry.commonStart < (A.test i).workingAnchor + d - R.backstep)
    (bounded : ExplicitBoundedSuppression G B) :
    ExplicitBoundedSuppression (shiftedCoupled G d hd) (shiftedProxies G d hd B hnarrow) where
  fringeRate := bounded.fringeRate
  fringeRate_positive := bounded.fringeRate_positive
  fringe := by
    intro M hM
    obtain ⟨K, hK, H, hbound⟩ := bounded.fringe M hM
    refine ⟨K, hK, shiftedFar G d hd H, ?_⟩
    intro i sign hp z hz hanchor hready hslope
    have hold : (A.test i).workingAnchor ≤ z.re := by
      change (A.test i).workingAnchor + d ≤ z.re at hanchor
      linarith
    exact hbound i sign hp z hz hold hready hslope
  centralRate := bounded.centralRate
  centralRate_positive := bounded.centralRate_positive
  central := by
    intro low high hlo horder
    obtain ⟨K, hK, H, hbound⟩ := bounded.central low high hlo horder
    refine ⟨K, hK, shiftedFar G d hd H, ?_⟩
    intro i hp z hz hanchor hready hlow hhigh
    have hold : (A.test i).workingAnchor ≤ z.re := by
      change (A.test i).workingAnchor + d ≤ z.re at hanchor
      linarith
    exact hbound i hp z hz hold hready hlow hhigh

/-- The upgrade from proxies starting within one allowance of the working anchors, with its precision displayed. -/
theorem upgrade_from_start_allowance_displayed {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (bounded : ExplicitBoundedSuppression G B) (central : LargeSlopeCentralSuppression G B)
    (elow : ℝ) (helow : 0 < elow) (hepslow : ∀ i j, elow ≤ (A.test i).geometry.epsilon j) (K : ℝ)
    (starts : ∀ i, (B.narrowing i).geometry.commonStart ≤ (A.test i).workingAnchor + K) :
    ∃ U : PrecedingTransitionUpgrade G B,
      U.precision = upgradeRate m G.sourcePrecision elow central.precision central.slopeThreshold
        bounded.centralRate bounded.fringeRate := by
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
  obtain ⟨upgrade, hprecision⟩ := wide_rectangle_upgrade_displayed (shiftedCoupled G d hd)
    (shiftedControl G d hd Q) (shiftedProxies G d hd B hnarrow)
    (shiftedExplicitBounded G d hd B hnarrow bounded) (shiftedCentral G d hd B hnarrow central)
    elow helow (fun i j => hepslow i j) hstart (preceding_free_rules (shiftedFamily A d hd) p)
  exact ⟨upgradeToOriginal G d hd B hnarrow upgrade, hprecision⟩

/-- A selected noninitial zero subtree has a preceding-transition upgrade on one common proxy family whose precision is
`zeroUpgradeRate`, for a common lower bound `e` of the angles, a speed number `N` past a level `L₀` and a lower bound
`acoef` of the positive coefficients. Source: `03-separation.tex:799–899,959–1058,1335–1407`. -/
theorem controlled_zero_subtree_preceding_upgrade_displayed {R : PacketRequest m n k b}
    {p : Fin m} {ell : Space m}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (G : CoupledFamily S.family S.evaluation p ell)
    (Q : CoupledQuantitativeControl G) (selection : SelectedCoupledFamily D.pathSupply G)
    (hp : 0 < p.val) (zero : CoupledSubtreeZero C p ell)
    (clock : ∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (offset : ℝ)
    (anchor : ∀ i, (S.family.test i).workingAnchor ≤ (S.family.test i).path.anchor + offset)
    (e : ℝ) (he : 0 < e) (heps : ∀ i j, e ≤ (S.family.test i).geometry.epsilon j)
    (N L₀ : ℝ) (hN : 0 ≤ N)
    (hspeed : ∀ i (j : Fin m) (hj : j.val + 1 < m) u, (S.family.test i).geometry.commonStart < u →
      L₀ ≤ (S.family.test i).path.referenceLog ⟨j.val + 1, hj⟩ u →
      L₀ ≤ (S.family.test i).path.referenceLog j u - (S.family.test i).path.referenceLog ⟨j.val + 1, hj⟩ u →
      ((S.family.test i).path.rate j u - (S.family.test i).path.rate ⟨j.val + 1, hj⟩ u) /
          ((S.family.test i).path.referenceLog j u - (S.family.test i).path.referenceLog ⟨j.val + 1, hj⟩ u) ≤
        N * (S.family.test i).path.rate ⟨j.val + 1, hj⟩ u)
    (acoef : ℝ) (hacoefpos : 0 < acoef)
    (hacoeff : ∀ r child, 0 < F.coefficient r child → acoef ≤ F.coefficient r child) :
    ∃ (B : CoupledProxyFamily G) (U : PrecedingTransitionUpgrade G B) (K : ℝ),
      0 ≤ K ∧ (∀ i, (B.narrowing i).geometry.commonStart ≤ (S.family.test i).workingAnchor + K) ∧
      U.precision = zeroUpgradeRate m G.sourcePrecision e B.comparison N acoef
        (∑ r, ∑ l, |F.coefficient r l|) (∑ j, Q.epsilon j) := by
  obtain ⟨source⟩ := Packages.separation_source_envelope_proof G Q
  obtain ⟨B, Kstart, starts⟩ := proxies_with_bounded_starts G Q source
    (fun H hH => leaf_anchor_forward_ready S H hH)
  obtain ⟨_, ⟨growth⟩⟩ := coupled_growth_propagation_proof G Q B
  obtain ⟨X, hXc, hXb, hXcen, hXl⟩ := exists_explicit_source_ratios G Q source B growth e he heps
    N L₀ hN hspeed acoef hacoefpos hacoeff
  have prelim :=
    Packages.separation_zero_subtree_preliminary_proof D D.pathSupply G selection Q B zero
  obtain ⟨K, left, C₀, hK, hC₀, hleft, hbound⟩ :=
    controlled_bounded_weighted_cuts Q hp B growth X.toRatios prelim Kstart starts
  obtain ⟨L, _, gap⟩ := leaf_bounded_cut_reference_gap B growth hp K hK left
    (fun i => (hleft i).2.2.1) (fun i => (hleft i).2.1)
  have nonempty (i : ℕ) : (leftProxyHeights B i (left i)).Nonempty := (hleft i).2.2.2.2.2.1
  have central_fraction := fun ρ hρ =>
    leaf_central_cut_height_threshold B X.toRatios left nonempty L gap offset anchor clock ρ hρ
  obtain ⟨bounded, central, hfr, hcr, hcp, hcs⟩ := leaf_suppression_from_bounded_cuts_explicit B growth X hp
    left C₀ L hC₀ (fun i => (hleft i).2.2.1) nonempty hbound gap central_fraction offset anchor clock
  have bounds (i : ℕ) : (B.narrowing i).geometry.commonStart ≤ (S.family.test i).workingAnchor + K :=
    (hleft i).2.2.2.1.le.trans (hleft i).2.1
  obtain ⟨U, hU⟩ := upgrade_from_start_allowance_displayed G Q B bounded central e he heps K bounds
  refine ⟨B, U, K, hK, bounds, ?_⟩
  have hfr' : bounded.fringeRate = fun M => G.sourcePrecision *
      boundedSlopeFactor G.sourcePrecision B.comparison (1 / 4) M (∑ j, Q.epsilon j) e /
        (4 * sourceRatioComparison B.comparison) :=
    funext fun M => by rw [hfr M, hXb, hXc]
  have hcr' : bounded.centralRate = fun _ high => G.sourcePrecision *
      boundedCentralSlopeFactor G.sourcePrecision B.comparison (1 / 4) high (∑ j, Q.epsilon j) e /
        (4 * sourceRatioComparison B.comparison) :=
    funext fun low => funext fun high => by rw [hcr low high, hXcen, hXc]
  unfold zeroUpgradeRate
  rw [hU, hcp, hcs, hfr', hcr', hXl]

#print axioms shiftedExplicitBounded
#print axioms upgrade_from_start_allowance_displayed
#print axioms controlled_zero_subtree_preceding_upgrade_displayed

end Hilbert16.CleanRoom
