import Hilbert16.Blueprint.CoupledPackets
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
import Hilbert16.CleanRoom.Calculus.NumberColumnTransfer
import Hilbert16.CleanRoom.Calculus.NumberExplicitRatios
import Hilbert16.CleanRoom.Calculus.NumberLargeSlopePackage
import Hilbert16.CleanRoom.Calculus.NumberLeafSuppression
import Hilbert16.CleanRoom.Calculus.NumberRateBounds
import Hilbert16.CleanRoom.Calculus.NumberRectangleUpgrades
import Hilbert16.CleanRoom.Calculus.NumberSlopeSourceRatios
import Hilbert16.CleanRoom.Calculus.NumberStoppedRectangle
import Hilbert16.CleanRoom.Calculus.NumberTubeGeometry
import Hilbert16.CleanRoom.Calculus.NumberZeroUpgrade
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.ControlledZeroWeightedCuts
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.BoundedCutHeights
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CutClockThresholds
import Hilbert16.Separation.SourceEnvelopePackage
import Hilbert16.ZeroTargets.AnalyticDepth
import Hilbert16.ZeroTargets.PrelimPackage
/-! # The upgrade of a selected zero subtree at a precision fixed by numbers

For proxies whose starts lie within one allowance of the working anchors and whose comparison constant is at most `c₀`,
a selected noninitial zero subtree has a preceding-transition upgrade whose precision is at least
`zeroUpgradeRate m σ₀ e c₀ N acoef Sall ε₀`, for a lower bound `σ₀` of the source precision, a common lower bound `e` of
the angles, an upper bound `ε₀` of the sum of the angle bounds of the quantitative control, a speed number `N` and a
lower bound `acoef` of the positive coefficients: a number of these alone. The central suppression is taken at the
precision of `c₀` (`LargeSlopeCentralSuppression.withPrecision`), which fixes the stopped slope, and the rates at that
slope are compared by monotonicity. Source: `03-separation.tex:799–899,959–1058,1335–1407`. -/

set_option autoImplicit false

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Hilbert16.InversePackets.DatumEstimates
open scoped BigOperators

namespace Hilbert16.CleanRoom

theorem one_le_admissibleTubeSlope (m : ℕ) (W ε : ℝ) : 1 ≤ admissibleTubeSlope m W ε := by
  unfold admissibleTubeSlope dependentTubeSlope closedTubeSlope
  exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))

theorem one_le_stoppedSlope (m : ℕ) (ν s : ℝ) : 1 ≤ stoppedSlope m ν s := by
  unfold stoppedSlope
  exact le_max_of_le_right (le_max_of_le_left (one_le_admissibleTubeSlope m _ _))

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- A selected noninitial zero subtree, with proxies of comparison at most `c₀` starting within one allowance of the
working anchors, has a preceding-transition upgrade on these proxies at a precision of at least
`zeroUpgradeRate m σ₀ e c₀ N acoef Sall ε₀`. Source: `03-separation.tex:799–899,959–1058,1335–1407`. -/
theorem controlled_zero_subtree_preceding_upgrade_ge {R : PacketRequest m n k b}
    {p : Fin m} {ell : Space m}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (G : CoupledFamily S.family S.evaluation p ell)
    (Q : CoupledQuantitativeControl G) (selection : SelectedCoupledFamily D.pathSupply G)
    (hp : 0 < p.val) (zero : CoupledSubtreeZero C p ell)
    (clock : ∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (offset : ℝ)
    (anchor : ∀ i, (S.family.test i).workingAnchor ≤ (S.family.test i).path.anchor + offset)
    (B : CoupledProxyFamily G) (Kstart : ℝ)
    (starts : ∀ i, (B.narrowing i).geometry.commonStart ≤ (S.family.test i).workingAnchor + Kstart)
    (e : ℝ) (he : 0 < e) (heps : ∀ i j, e ≤ (S.family.test i).geometry.epsilon j)
    (N L₀ : ℝ) (hN : 0 ≤ N)
    (hspeed : ∀ i (j : Fin m) (hj : j.val + 1 < m) u, (S.family.test i).geometry.commonStart < u →
      L₀ ≤ (S.family.test i).path.referenceLog ⟨j.val + 1, hj⟩ u →
      L₀ ≤ (S.family.test i).path.referenceLog j u - (S.family.test i).path.referenceLog ⟨j.val + 1, hj⟩ u →
      ((S.family.test i).path.rate j u - (S.family.test i).path.rate ⟨j.val + 1, hj⟩ u) /
          ((S.family.test i).path.referenceLog j u - (S.family.test i).path.referenceLog ⟨j.val + 1, hj⟩ u) ≤
        N * (S.family.test i).path.rate ⟨j.val + 1, hj⟩ u)
    (acoef : ℝ) (hacoefpos : 0 < acoef)
    (hacoeff : ∀ r child, 0 < F.coefficient r child → acoef ≤ F.coefficient r child)
    (σ₀ c₀ ε₀ : ℝ) (hσ₀ : 0 < σ₀) (hσ : σ₀ ≤ G.sourcePrecision) (hc : B.comparison ≤ c₀)
    (hε : ∑ j, Q.epsilon j ≤ ε₀) :
    ∃ (U : PrecedingTransitionUpgrade G B) (K : ℝ),
      0 ≤ K ∧ (∀ i, (B.narrowing i).geometry.commonStart ≤ (S.family.test i).workingAnchor + K) ∧
      zeroUpgradeRate m σ₀ e c₀ N acoef (∑ r, ∑ l, |F.coefficient r l|) ε₀ ≤ U.precision := by
  obtain ⟨source⟩ := Packages.separation_source_envelope_proof G Q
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
  have hBc := B.comparison_positive
  have hSall : 0 ≤ ∑ r, ∑ l, |F.coefficient r l| :=
    Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  have hεs : 0 ≤ ∑ j, Q.epsilon j := Finset.sum_nonneg fun j _ => (Q.epsilon_positive j).le
  have hε₀ : 0 ≤ ε₀ := hεs.trans hε
  have hνpos : 0 < min 1 (largeSlopeSourceFactor N c₀ (1 / 4) acoef (∑ r, ∑ l, |F.coefficient r l|)) / 2 :=
    half_pos (lt_min one_pos (largeSlopeSourceFactor_pos (hBc.trans_le hc) (by norm_num) hacoefpos hSall))
  have hνle : min 1 (largeSlopeSourceFactor N c₀ (1 / 4) acoef (∑ r, ∑ l, |F.coefficient r l|)) / 2 ≤
      central.precision := by
    rw [hcp, hXl]
    exact div_le_div_of_nonneg_right (min_le_min le_rfl
      (largeSlopeSourceFactor_anti hN (by norm_num) (by norm_num) hacoefpos.le hSall hBc hc)) (by norm_num)
  obtain ⟨U, hU⟩ := upgrade_from_start_allowance_displayed G Q B bounded
    (central.withPrecision _ hνpos hνle) e he heps K bounds
  refine ⟨U, K, hK, bounds, ?_⟩
  have hs' : (central.withPrecision _ hνpos hνle).slopeThreshold = 1 := hcs
  have hp' : (central.withPrecision _ hνpos hνle).precision =
      min 1 (largeSlopeSourceFactor N c₀ (1 / 4) acoef (∑ r, ∑ l, |F.coefficient r l|)) / 2 := rfl
  rw [hU, hs', hp']
  unfold zeroUpgradeRate
  have hsrc₀ : 0 < sourceRatioComparison c₀ := sourceRatioComparison_pos c₀
  have hsrc : 4 * sourceRatioComparison B.comparison ≤ 4 * sourceRatioComparison c₀ :=
    mul_le_mul_of_nonneg_left (sourceRatioComparison_mono hc) (by norm_num)
  have hsrcB : 0 < 4 * sourceRatioComparison B.comparison :=
    mul_pos (by norm_num) (sourceRatioComparison_pos _)
  apply upgradeRate_mono hσ₀ hσ he hνpos
  · beta_reduce
    rw [hcr, hXcen, hXc]
    have hS := one_le_stoppedSlope m
      (min 1 (largeSlopeSourceFactor N c₀ (1 / 4) acoef (∑ r, ∑ l, |F.coefficient r l|)) / 2) 1
    have hf := boundedCentralSlopeFactor_anti (by norm_num : (0 : ℝ) < 1 / 4) (zero_le_one.trans hS) hσ₀.le hσ
      hBc hc hεs hε he
    have hf₀ := boundedCentralSlopeFactor_pos (σ := σ₀) (comparison := c₀) (ρ := 1 / 4)
      (M := stoppedSlope m (min 1 (largeSlopeSourceFactor N c₀ (1 / 4) acoef (∑ r, ∑ l, |F.coefficient r l|)) / 2) 1)
      hσ₀ hε₀ he
    have hnum := mul_le_mul hσ hf hf₀.le G.sourcePrecision_positive.le
    calc
      _ ≤ G.sourcePrecision * boundedCentralSlopeFactor G.sourcePrecision B.comparison (1 / 4) _
            (∑ j, Q.epsilon j) e / (4 * sourceRatioComparison c₀) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg G.sourcePrecision_positive.le (hf₀.le.trans hf)) hsrcB hsrc
  · beta_reduce
    rw [hfr, hXb, hXc]
    have hS := one_le_stoppedSlope m
      (min 1 (largeSlopeSourceFactor N c₀ (1 / 4) acoef (∑ r, ∑ l, |F.coefficient r l|)) / 2) 1
    have hM : 0 ≤ (1 + stoppedSlope m
        (min 1 (largeSlopeSourceFactor N c₀ (1 / 4) acoef (∑ r, ∑ l, |F.coefficient r l|)) / 2) 1) * Real.exp 1 :=
      mul_nonneg (by linarith) (Real.exp_pos _).le
    have hf := boundedSlopeFactor_anti (by norm_num : (0 : ℝ) < 1 / 4) hM hσ₀.le hσ hBc hc hεs hε he
    have hf₀ := boundedSlopeFactor_pos (σ := σ₀) (comparison := c₀) (ρ := 1 / 4)
      (M := (1 + stoppedSlope m
        (min 1 (largeSlopeSourceFactor N c₀ (1 / 4) acoef (∑ r, ∑ l, |F.coefficient r l|)) / 2) 1) * Real.exp 1)
      hσ₀ hε₀ he
    have hnum := mul_le_mul hσ hf hf₀.le G.sourcePrecision_positive.le
    calc
      _ ≤ G.sourcePrecision * boundedSlopeFactor G.sourcePrecision B.comparison (1 / 4) _
            (∑ j, Q.epsilon j) e / (4 * sourceRatioComparison c₀) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg G.sourcePrecision_positive.le (hf₀.le.trans hf)) hsrcB hsrc

#print axioms one_le_stoppedSlope
#print axioms controlled_zero_subtree_preceding_upgrade_ge

end Hilbert16.CleanRoom
