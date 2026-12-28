import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.NarrowingStartColumns.Part1
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularMeasuredBoundedRatios
import Hilbert16.CleanRoom.Calculus.AngularMeasuredBoundedSuppression
import Hilbert16.CleanRoom.Calculus.AngularMeasuredStoppedClock
import Hilbert16.CleanRoom.Calculus.AngularRectangleClockMeasured
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberBoundedSlopePackage
import Hilbert16.CleanRoom.Calculus.NumberColumnTransfer
import Hilbert16.CleanRoom.Calculus.NumberExplicitRatios
import Hilbert16.CleanRoom.Calculus.NumberLargeSlopePackage
import Hilbert16.CleanRoom.Calculus.NumberRateBounds
import Hilbert16.CleanRoom.Calculus.NumberRectangleCosts
import Hilbert16.CleanRoom.Calculus.NumberRectangleUpgrades
import Hilbert16.CleanRoom.Calculus.NumberSlopeSourceRatios
import Hilbert16.CleanRoom.Calculus.NumberStoppedRectangle
import Hilbert16.CleanRoom.Calculus.NumberWeightedUpgradeBound
import Hilbert16.CleanRoom.Calculus.NumberZeroUpgradeBound
import Hilbert16.CleanRoom.Calculus.TerminalSlopeSuppressionClock
import Hilbert16.CleanRoom.Calculus.TerminalWeightedUpgradeClock
import Hilbert16.Separation.Pending.ReferenceBackstep
import Hilbert16.Separation.PrecedingTubeAdmissible
/-! # The measured preceding-fringe upgrade

The stopped rectangle and the bounded-slope estimate control the same
raw coefficient. Their minimum is the upgrade rate, with the usual
fixed width for the preceding real ray. Source: 03-separation.tex:959–1053,1363–1389.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The upgrade rate using the actual bound of the critical sources. -/
noncomputable def measuredUpgradeRate (m : ℕ) (σ elow ν s : ℝ)
    (central : ℝ → ℝ → ℝ) (fringe : ℝ → ℝ) : ℝ :=
  min (measuredStoppedRate σ elow ν (central (stoppedSlope m ν s) (stoppedSlope m ν s)))
    (fringe ((1 + stoppedSlope m ν s) * Real.exp 1))

/-- At the inherited clock, the two estimates give the same uniform left margin. -/
theorem admissible_preceding_transition_upgrade_measured_clockWithin
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    {v : ℝ} (bounded : ClockedBoundedSuppression G B v) (central : LargeSlopeCentralSuppression G B)
    (controlClock : ClockValuesAtMost Q.far.threshold v) (proxyClock : ClockValuesAtMost B.far.threshold v)
    (centralClock : ClockValuesAtMost central.far.threshold v) {σ elow : ℝ} (hσ : 0 < σ)
    (helow : 0 < elow) (hepslow : ∀ i j, j < p → elow ≤ (A.test i).geometry.epsilon j)
    (paid : PrecedingJoinSourceFloor G σ)
    (hstart : ∀ i, (B.narrowing i).geometry.commonStart ≤ (A.test i).workingAnchor)
    (hadm : ∀ i (hp : 0 < p.val), PrecedingTubeAdmissible A p i hp)
    {cLog : ℝ} (hcLog : 0 < cLog) (rate : ReferenceRateBelow A cLog) :
    ∃ U : PrecedingTransitionUpgrade G B,
      U.precision = measuredUpgradeRate m σ elow central.precision central.slopeThreshold
        bounded.centralRate bounded.fringeRate ∧ U.anchorMargin ≤ cLog * Real.log 3 + 2 ∧
      ClockValuesAtMost U.far.threshold (v + (cLog * Real.log 3 + 1)) := by
  obtain ⟨K, c, M, hcEq, hMEq, hK, hc, hM, rectangleFar, rectangleClock, _, hrectangle⟩ :=
    exists_dependent_admissible_measured_rectangle_suppression_clockWithin Q B bounded central Q.far
      controlClock proxyClock controlClock centralClock hσ helow hepslow paid
  obtain ⟨U, precision, margin, clock⟩ := preceding_transition_upgrade_of_rectangle_clockWithin G Q B
    bounded controlClock hc hM ⟨K, hK, rectangleFar, rectangleClock, hrectangle⟩ hstart hadm hcLog rate
  refine ⟨U, ?_, margin, clock⟩
  rw [precision, hcEq, hMEq]
  rfl

/-- At a precision at most one, the measured amplitude dominates the
amplitude obtained from two copies of the family precision. -/
theorem rectangleAmplitude_le_measured {σ e : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (he : 0 < e) :
    rectangleAmplitude σ e (1 / 2) ≤ measuredRectangleAmplitude σ e (1 / 2) := by
  have exp0 : 0 ≤ Real.exp (-(1 / 2 : ℝ)) := (Real.exp_pos _).le
  have cosine0 : 0 ≤ min (innerCosineConstant e) 1 / 2 := by
    unfold innerCosineConstant
    exact div_nonneg (le_min (le_min (by positivity) (by norm_num)) (by norm_num)) (by norm_num)
  have hsmall : smallReferenceCost σ e ≤ smallReferenceCost 1 e := by
    unfold smallReferenceCost
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσ1 cosine0) (Real.exp_pos _).le
  apply div_le_div_of_nonneg_right _ (Real.exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ hσ.le
  unfold rectangleSourceCost
  exact min_le_min (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hσ1 exp0)
    ((min_le_right _ _).trans (mul_le_mul_of_nonneg_right hsmall exp0))

/-- The measured amplitude is positive at any positive floor and angle. -/
theorem measuredRectangleAmplitude_pos {σ e ε : ℝ} (hσ : 0 < σ) (he : 0 < e) :
    0 < measuredRectangleAmplitude σ e ε := by
  unfold measuredRectangleAmplitude smallReferenceCost innerCosineConstant
  have hangle : 0 < min (e / 2 / 8) (1 / 2) := lt_min (by positivity) (by norm_num)
  positivity

/-- The same numerical rate can be spent in the measured upgrade. -/
theorem upgradeRate_le_measured {m : ℕ} {σ e ν s : ℝ} {cr cr' : ℝ → ℝ → ℝ}
    {fr fr' : ℝ → ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (he : 0 < e) (hν : 0 < ν)
    (hcr : cr (stoppedSlope m ν s) (stoppedSlope m ν s) ≤ cr' (stoppedSlope m ν s) (stoppedSlope m ν s))
    (hfr : fr ((1 + stoppedSlope m ν s) * Real.exp 1) ≤ fr' ((1 + stoppedSlope m ν s) * Real.exp 1)) :
    upgradeRate m σ e ν s cr fr ≤ measuredUpgradeRate m σ e ν s cr' fr' := by
  unfold upgradeRate measuredUpgradeRate
  apply min_le_min _ hfr
  rw [stoppedRate_eq hσ he]
  unfold measuredStoppedRate
  conv_rhs =>
    rw [mul_assoc (measuredRectangleAmplitude σ e (1 / 2)), ← mul_assoc,
      rectangleFactor_mul (measuredRectangleAmplitude_pos hσ he)]
  exact mul_le_mul_of_nonneg_right (min_le_min (rectangleAmplitude_le_measured hσ hσ1 he)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcr (by norm_num)) (Real.exp_pos _).le))
    (stoppedShape_nonneg hν)

private theorem measured_rate_quotient_le {a b c c' : ℝ}
    (hab : a ≤ b) (hb : 0 ≤ b) (hc : 0 < c) (hcc : c ≤ c') : a / c' / 2 ≤ b / c / 2 := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (div_le_div_of_nonneg_right hab (hc.trans_le hcc).le).trans (div_le_div_of_nonneg_left hb hc hcc)

/-- The fixed physical floor and the numerical geometry bounds pay the
preceding upgrade with the usual numerical rate. -/
theorem preceding_upgrade_of_measured_sources_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (X : ExplicitSourceRatios G B) (hXc : X.comparison = sourceRatioComparison B.comparison)
    {v : ℝ} (ratiosClock : ClockValuesAtMost X.far.threshold v)
    (proxyClock : ClockValuesAtMost B.far.threshold v) (controlClock : ClockValuesAtMost Q.far.threshold v)
    (L : CoupledLeftColumns G B growth) (W : WeightedCoupledEstimate G B L)
    (preliminary : PreliminaryCoupledDecay G B)
    (hrule : A.PrecedingFreeRules p)
    (e : ℝ) (he : 0 < e) (heps : ∀ i j, j < p → e ≤ (A.test i).geometry.epsilon j)
    (N L₀ : ℝ) (hN : 0 ≤ N)
    (hspeed : ∀ i (j : Fin m) (hj : j.val + 1 < m) u, (A.test i).geometry.commonStart < u →
      L₀ ≤ (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u →
      L₀ ≤ (A.test i).path.referenceLog j u - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u →
      ((A.test i).path.rate j u - (A.test i).path.rate ⟨j.val + 1, hj⟩ u) /
          ((A.test i).path.referenceLog j u - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u) ≤
        N * (A.test i).path.rate ⟨j.val + 1, hj⟩ u)
    (acoef : ℝ) (hacoefpos : 0 < acoef)
    (hacoeff : ∀ r child, 0 < F.coefficient r child → acoef ≤ F.coefficient r child)
    (σ₀ c₀ ε₀ : ℝ) (hσ₀ : 0 < σ₀) (hσ1 : σ₀ ≤ 1) (joinPaid : PrecedingJoinSourceFloor G σ₀)
    {older : ℝ} (older0 : 0 < older)
    (gain : ∀ i (j r : Fin m) (u : ℝ), j < r → (A.test i).geometry.commonStart < u →
      (A.test i).path.referenceLog r u ≤ (A.test i).path.referenceLog j u →
      older ≤ Real.exp (((A.test i).path.referenceLog j u -
        (A.test i).path.referenceLog r u) / 2))
    (olderPaid : JoinSourceFloorWithGain G σ₀ older)
    (hc : B.comparison ≤ c₀) (hε : ∑ j, Q.epsilon j ≤ ε₀)
    {cLog : ℝ} (hcLog : 0 < cLog) (rate : ReferenceRateBelow A cLog) :
    ∃ U : PrecedingTransitionUpgrade G B,
      weightedUpgradeRate m σ₀ e c₀ N acoef (∑ r, ∑ l, |F.coefficient r l|) ε₀ ≤ U.precision ∧
      U.anchorMargin ≤ cLog * Real.log 3 + 2 ∧
      ClockValuesAtMost U.far.threshold (v + (cLog * Real.log 3 + 1)) := by
  obtain ⟨bounded, hfr, hcr⟩ := separation_measured_bounded_slope_suppression_clockWithin G Q B growth X.toRatios L preliminary
    ratiosClock proxyClock controlClock e he heps hσ₀ older0 gain olderPaid
  obtain ⟨central, centralClock, hcp, hcs⟩ := separation_large_slope_central_explicit_clockWithin G Q B growth
    X.toRatios L W ratiosClock proxyClock N L₀ hN hspeed
    acoef hacoefpos hacoeff
  have hBc := B.comparison_positive
  have hSall : 0 ≤ ∑ r, ∑ l, |F.coefficient r l| :=
    Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  have hεs : 0 ≤ ∑ j, Q.epsilon j := Finset.sum_nonneg fun j _ => (Q.epsilon_positive j).le
  have hε₀ : 0 ≤ ε₀ := hεs.trans hε
  have hνpos : 0 < min (largeSlopeSourceFactor N c₀ (1 / 4) acoef (∑ r, ∑ l, |F.coefficient r l|)) 1 / 2 :=
    half_pos (lt_min (largeSlopeSourceFactor_pos (hBc.trans_le hc) (by norm_num) hacoefpos hSall) one_pos)
  have hνle : min (largeSlopeSourceFactor N c₀ (1 / 4) acoef (∑ r, ∑ l, |F.coefficient r l|)) 1 / 2 ≤
      central.precision := by
    rw [hcp]
    exact div_le_div_of_nonneg_right (min_le_min
      (largeSlopeSourceFactor_anti hN (by norm_num) (by norm_num) hacoefpos.le hSall hBc hc) le_rfl) (by norm_num)
  obtain ⟨U, hU, hmargin, farClock⟩ := admissible_preceding_transition_upgrade_measured_clockWithin
    Q B bounded (central.withPrecision _ hνpos hνle) controlClock proxyClock centralClock
    hσ₀ he heps joinPaid (Blueprint.narrowing_commonStart_le_anchor L)
    (fun i hp => ControlledPacketTests.PrecedingFreeRules.admissible hrule i hp) hcLog rate
  refine ⟨U, ?_, hmargin, farClock⟩
  have hs' : (central.withPrecision _ hνpos hνle).slopeThreshold = 1 := hcs
  have hp' : (central.withPrecision _ hνpos hνle).precision =
      min (largeSlopeSourceFactor N c₀ (1 / 4) acoef (∑ r, ∑ l, |F.coefficient r l|)) 1 / 2 := rfl
  rw [hU, hs', hp']
  unfold weightedUpgradeRate
  have hsrcB : 0 < sourceRatioComparison B.comparison := sourceRatioComparison_pos _
  have hsrc : sourceRatioComparison B.comparison ≤ sourceRatioComparison c₀ := sourceRatioComparison_mono hc
  have hW2 : σ₀ / 2 ≤ (1 : ℝ) / 2 := div_le_div_of_nonneg_right hσ1 (by norm_num)
  have hW0 : 0 ≤ (1 / 2 : ℝ) := by norm_num
  apply upgradeRate_le_measured hσ₀ hσ1 he hνpos
  · rw [hcr, ExplicitSourceRatios.toRatios_comparison, hXc]
    have hS := one_le_stoppedSlope m
      (min (largeSlopeSourceFactor N c₀ (1 / 4) acoef (∑ r, ∑ l, |F.coefficient r l|)) 1 / 2) 1
    have hf := boundedCentralSlopeFactor_anti (by norm_num : (0 : ℝ) < 1 / 4) (zero_le_one.trans hS) hσ₀.le le_rfl
      hBc hc hεs hε he
    have hf₀ := boundedCentralSlopeFactor_pos (σ := σ₀) (comparison := c₀) (ρ := 1 / 4)
      (M := stoppedSlope m
        (min (largeSlopeSourceFactor N c₀ (1 / 4) acoef (∑ r, ∑ l, |F.coefficient r l|)) 1 / 2) 1) hσ₀ hε₀ he
    exact measured_rate_quotient_le (mul_le_mul hW2 hf hf₀.le hW0) (mul_nonneg hW0 (hf₀.le.trans hf)) hsrcB hsrc
  · rw [hfr, ExplicitSourceRatios.toRatios_comparison, hXc]
    have hS := one_le_stoppedSlope m
      (min (largeSlopeSourceFactor N c₀ (1 / 4) acoef (∑ r, ∑ l, |F.coefficient r l|)) 1 / 2) 1
    have hM : 0 ≤ (1 + stoppedSlope m
        (min (largeSlopeSourceFactor N c₀ (1 / 4) acoef (∑ r, ∑ l, |F.coefficient r l|)) 1 / 2) 1) * Real.exp 1 :=
      mul_nonneg (by linarith) (Real.exp_pos _).le
    have hf := boundedSlopeFactor_anti (by norm_num : (0 : ℝ) < 1 / 4) hM hσ₀.le le_rfl hBc hc hεs hε he
    have hf₀ := boundedSlopeFactor_pos (σ := σ₀) (comparison := c₀) (ρ := 1 / 4)
      (M := (1 + stoppedSlope m
        (min (largeSlopeSourceFactor N c₀ (1 / 4) acoef (∑ r, ∑ l, |F.coefficient r l|)) 1 / 2) 1) * Real.exp 1)
      hσ₀ hε₀ he
    exact measured_rate_quotient_le (mul_le_mul hW2 hf hf₀.le hW0) (mul_nonneg hW0 (hf₀.le.trans hf)) hsrcB hsrc

#print axioms admissible_preceding_transition_upgrade_measured_clockWithin
#print axioms upgradeRate_le_measured
#print axioms preceding_upgrade_of_measured_sources_clockWithin

end Hilbert16.CleanRoom
