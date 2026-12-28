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
import Hilbert16.CleanRoom.Calculus.NumberBoundedSlopePackage
import Hilbert16.CleanRoom.Calculus.NumberExplicitRatios
import Hilbert16.CleanRoom.Calculus.NumberLargeSlopePackage
import Hilbert16.CleanRoom.Calculus.NumberRateBounds
import Hilbert16.CleanRoom.Calculus.NumberRectangleUpgrades
import Hilbert16.CleanRoom.Calculus.NumberSlopeSourceRatios
import Hilbert16.CleanRoom.Calculus.NumberStoppedRectangle
import Hilbert16.CleanRoom.Calculus.NumberZeroUpgradeBound
import Hilbert16.ZeroTargets.PrelimPackage
/-! # The upgrade from the weighted estimate at a precision fixed by numbers

The weighted estimate gives both slope regimes with displayed rates (`separation_bounded_slope_suppression_explicit`,
`separation_large_slope_central_explicit`), from source ratios with displayed factors (`ExplicitSourceRatios`); the
central suppression is taken at the precision of an upper bound `c₀` of the proxies' comparison, and the wide rectangle
turns them into a preceding-transition upgrade (`wide_rectangle_upgrade_displayed`). Its precision is at least
`weightedUpgradeRate m σ₀ e c₀ N acoef Sall ε₀`, a number of a lower bound `σ₀` of the source and weighted
precisions, a lower bound `e` of the angles, `c₀`, the speed number `N`, a lower bound `acoef` of the positive
coefficients, the sum `Sall` of the absolute coefficients and an upper bound `ε₀` of the sum of the angle bounds.
Source: `03-separation.tex:909–1058,1401–1407`. -/

set_option autoImplicit false

open Set Hilbert16.Blueprint Hilbert16.Separation
open scoped BigOperators

namespace Hilbert16.CleanRoom

/-- The precision of the upgrade from the weighted estimate. -/
noncomputable def weightedUpgradeRate (m : ℕ) (σ e comparison N acoef Sall εs : ℝ) : ℝ :=
  upgradeRate m σ e (min (largeSlopeSourceFactor N comparison (1 / 4) acoef Sall) 1 / 2) 1
    (fun _ high => σ / 2 * boundedCentralSlopeFactor σ comparison (1 / 4) high εs e /
      sourceRatioComparison comparison / 2)
    (fun M => σ / 2 * boundedSlopeFactor σ comparison (1 / 4) M εs e / sourceRatioComparison comparison / 2)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- Two quotients by the target comparison, ordered by the numerators and the comparisons. -/
private theorem rate_quotient_le {a b c c' : ℝ} (hab : a ≤ b) (hb : 0 ≤ b) (hc : 0 < c) (hcc : c ≤ c') :
    a / c' / 2 ≤ b / c / 2 := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc a / c' ≤ b / c' := div_le_div_of_nonneg_right hab (hc.trans_le hcc).le
    _ ≤ b / c := div_le_div_of_nonneg_left hb hc hcc

/-- The upgrade from the weighted estimate has precision at least `weightedUpgradeRate m σ₀ e c₀ N acoef Sall ε₀`. -/
theorem preceding_upgrade_of_weighted_ge (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (X : ExplicitSourceRatios G B) (hXc : X.comparison = sourceRatioComparison B.comparison)
    (L : CoupledLeftColumns G B growth) (W : WeightedCoupledEstimate G B L)
    (hrule : A.PrecedingFreeRules p)
    (e : ℝ) (he : 0 < e) (heps : ∀ i j, e ≤ (A.test i).geometry.epsilon j)
    (N L₀ : ℝ) (hN : 0 ≤ N)
    (hspeed : ∀ i (j : Fin m) (hj : j.val + 1 < m) u, (A.test i).geometry.commonStart < u →
      L₀ ≤ (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u →
      L₀ ≤ (A.test i).path.referenceLog j u - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u →
      ((A.test i).path.rate j u - (A.test i).path.rate ⟨j.val + 1, hj⟩ u) /
          ((A.test i).path.referenceLog j u - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u) ≤
        N * (A.test i).path.rate ⟨j.val + 1, hj⟩ u)
    (acoef : ℝ) (hacoefpos : 0 < acoef)
    (hacoeff : ∀ r child, 0 < F.coefficient r child → acoef ≤ F.coefficient r child)
    (σ₀ c₀ ε₀ : ℝ) (hσ₀ : 0 < σ₀) (hσW : σ₀ ≤ W.precision) (hσ : σ₀ ≤ G.sourcePrecision)
    (hc : B.comparison ≤ c₀) (hε : ∑ j, Q.epsilon j ≤ ε₀) :
    ∃ U : PrecedingTransitionUpgrade G B,
      weightedUpgradeRate m σ₀ e c₀ N acoef (∑ r, ∑ l, |F.coefficient r l|) ε₀ ≤ U.precision := by
  obtain ⟨bounded, hfr, hcr⟩ := separation_bounded_slope_suppression_explicit G Q B growth X.toRatios L W e he (fun i j _ => heps i j)
  obtain ⟨central, hcp, hcs⟩ := separation_large_slope_central_explicit G Q B growth X.toRatios L W N L₀ hN hspeed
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
  obtain ⟨U, hU⟩ := wide_rectangle_upgrade_displayed G Q B bounded (central.withPrecision _ hνpos hνle)
    e he heps (Blueprint.narrowing_commonStart_le_anchor L) hrule
  refine ⟨U, ?_⟩
  have hs' : (central.withPrecision _ hνpos hνle).slopeThreshold = 1 := hcs
  have hp' : (central.withPrecision _ hνpos hνle).precision =
      min (largeSlopeSourceFactor N c₀ (1 / 4) acoef (∑ r, ∑ l, |F.coefficient r l|)) 1 / 2 := rfl
  rw [hU, hs', hp']
  unfold weightedUpgradeRate
  have hsrcB : 0 < sourceRatioComparison B.comparison := sourceRatioComparison_pos _
  have hsrc : sourceRatioComparison B.comparison ≤ sourceRatioComparison c₀ := sourceRatioComparison_mono hc
  have hW2 : σ₀ / 2 ≤ W.precision / 2 := div_le_div_of_nonneg_right hσW (by norm_num)
  have hW0 : 0 ≤ W.precision / 2 := (half_pos W.precision_positive).le
  apply upgradeRate_mono hσ₀ hσ he hνpos
  · beta_reduce
    rw [hcr, ExplicitSourceRatios.toRatios_comparison, hXc]
    have hS := one_le_stoppedSlope m
      (min (largeSlopeSourceFactor N c₀ (1 / 4) acoef (∑ r, ∑ l, |F.coefficient r l|)) 1 / 2) 1
    have hf := boundedCentralSlopeFactor_anti (by norm_num : (0 : ℝ) < 1 / 4) (zero_le_one.trans hS) hσ₀.le hσ
      hBc hc hεs hε he
    have hf₀ := boundedCentralSlopeFactor_pos (σ := σ₀) (comparison := c₀) (ρ := 1 / 4)
      (M := stoppedSlope m
        (min (largeSlopeSourceFactor N c₀ (1 / 4) acoef (∑ r, ∑ l, |F.coefficient r l|)) 1 / 2) 1) hσ₀ hε₀ he
    exact rate_quotient_le (mul_le_mul hW2 hf hf₀.le hW0) (mul_nonneg hW0 (hf₀.le.trans hf)) hsrcB hsrc
  · beta_reduce
    rw [hfr, ExplicitSourceRatios.toRatios_comparison, hXc]
    have hS := one_le_stoppedSlope m
      (min (largeSlopeSourceFactor N c₀ (1 / 4) acoef (∑ r, ∑ l, |F.coefficient r l|)) 1 / 2) 1
    have hM : 0 ≤ (1 + stoppedSlope m
        (min (largeSlopeSourceFactor N c₀ (1 / 4) acoef (∑ r, ∑ l, |F.coefficient r l|)) 1 / 2) 1) * Real.exp 1 :=
      mul_nonneg (by linarith) (Real.exp_pos _).le
    have hf := boundedSlopeFactor_anti (by norm_num : (0 : ℝ) < 1 / 4) hM hσ₀.le hσ hBc hc hεs hε he
    have hf₀ := boundedSlopeFactor_pos (σ := σ₀) (comparison := c₀) (ρ := 1 / 4)
      (M := (1 + stoppedSlope m
        (min (largeSlopeSourceFactor N c₀ (1 / 4) acoef (∑ r, ∑ l, |F.coefficient r l|)) 1 / 2) 1) * Real.exp 1)
      hσ₀ hε₀ he
    exact rate_quotient_le (mul_le_mul hW2 hf hf₀.le hW0) (mul_nonneg hW0 (hf₀.le.trans hf)) hsrcB hsrc

#print axioms preceding_upgrade_of_weighted_ge

end Hilbert16.CleanRoom
