import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AbsoluteBoundedJoinRatios
import Hilbert16.CleanRoom.Calculus.AbsoluteCentralComparisons
import Hilbert16.CleanRoom.Calculus.AbsoluteCentralJoinRatios
import Hilbert16.CleanRoom.Calculus.AbsoluteCutoffGtBounded
import Hilbert16.CleanRoom.Calculus.AbsoluteFringeComparisons
import Hilbert16.CleanRoom.Calculus.NumberColumnTransfer
import Hilbert16.CleanRoom.Calculus.NumberCutoffEqLarge
import Hilbert16.CleanRoom.Calculus.NumberCutoffGtLarge
import Hilbert16.CleanRoom.Calculus.NumberExplicitRatios
import Hilbert16.CleanRoom.Calculus.NumberJoinSlopeRatios
import Hilbert16.CleanRoom.Calculus.NumberRectangleCosts
import Hilbert16.CleanRoom.Calculus.NumberRectangleUpgrades
import Hilbert16.CleanRoom.Calculus.NumberSlopeSourceRatios
import Hilbert16.CleanRoom.Calculus.NumberStoppedRectangle
import Hilbert16.CleanRoom.Calculus.NumberZeroUpgrade
import Hilbert16.Separation.CutoffGtSmall
/-! # Lower bounds of the upgrade precision by numbers

The displayed rates are monotone in their inputs: the rectangle amplitude and the stopped rate increase with the source
precision and the central rate (`stoppedRate_mono`), so the upgrade rate does (`upgradeRate_mono`); the bounded factors
increase with the source precision and decrease with the comparison and the sum of the angle bounds
(`boundedSlopeFactor_anti`, `boundedCentralSlopeFactor_anti`), and the large factor decreases with the comparison
(`largeSlopeSourceFactor_anti`). A large-slope central suppression holds at every smaller precision
(`LargeSlopeCentralSuppression.withPrecision`). Source: `03-separation.tex:909–1058,1396–1407`. -/

set_option autoImplicit false

open Set Hilbert16.Blueprint Hilbert16.Separation
open scoped BigOperators

namespace Hilbert16.CleanRoom

/-! ## The stopped rate and the upgrade rate -/

theorem smallReferenceCost_mono {σ σ' e : ℝ} (he : 0 < e) (h : σ ≤ σ') :
    smallReferenceCost σ e ≤ smallReferenceCost σ' e := by
  unfold smallReferenceCost
  have hc : 0 ≤ min (innerCosineConstant e) 1 / 2 := by
    unfold innerCosineConstant
    positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hc) (Real.exp_pos _).le

theorem rectangleSourceCost_pos {σ e ε : ℝ} (hσ : 0 < σ) (he : 0 < e) : 0 < rectangleSourceCost σ e ε := by
  unfold rectangleSourceCost smallReferenceCost innerCosineConstant
  positivity

theorem rectangleSourceCost_mono {σ σ' e ε : ℝ} (he : 0 < e) (h : σ ≤ σ') :
    rectangleSourceCost σ e ε ≤ rectangleSourceCost σ' e ε := by
  unfold rectangleSourceCost
  exact min_le_min (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
    (min_le_min le_rfl (mul_le_mul_of_nonneg_right (smallReferenceCost_mono he h) (Real.exp_pos _).le))

theorem rectangleAmplitude_pos {σ e ε : ℝ} (hσ : 0 < σ) (he : 0 < e) : 0 < rectangleAmplitude σ e ε := by
  unfold rectangleAmplitude
  have := rectangleSourceCost_pos (ε := ε) hσ he
  positivity

theorem rectangleAmplitude_mono {σ σ' e ε : ℝ} (hσ : 0 < σ) (he : 0 < e) (h : σ ≤ σ') :
    rectangleAmplitude σ e ε ≤ rectangleAmplitude σ' e ε := by
  unfold rectangleAmplitude
  apply div_le_div_of_nonneg_right _ (Real.exp_pos _).le
  exact mul_le_mul h (rectangleSourceCost_mono he h) (rectangleSourceCost_pos hσ he).le (hσ.le.trans h)

theorem rectangleKappa_pi_pos {ν : ℝ} (hν : 0 < ν) : 0 < rectangleKappa Real.pi ν := by
  unfold rectangleKappa
  have := Real.pi_pos
  positivity

theorem rectangleKappa_pi_le (ν : ℝ) : rectangleKappa Real.pi ν ≤ Real.pi / (4 * (Real.pi + 1)) :=
  (min_le_right _ _).trans (min_le_right _ _)

/-- The angular shape factor of the stopped rate is nonnegative. -/
theorem stoppedShape_nonneg {ν : ℝ} (hν : 0 < ν) :
    0 ≤ Real.sinh (rectangleKappa Real.pi ν / 2) * Real.cos (rectangleKappa Real.pi ν * (Real.pi + 1 / 2)) := by
  have hκ := rectangleKappa_pi_pos hν
  have hκle := rectangleKappa_pi_le ν
  have hpi := Real.pi_pos
  have hs : 0 ≤ Real.sinh (rectangleKappa Real.pi ν / 2) := Real.sinh_nonneg_iff.mpr (by linarith)
  have hc : 0 ≤ Real.cos (rectangleKappa Real.pi ν * (Real.pi + 1 / 2)) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · nlinarith
    · have h1 : rectangleKappa Real.pi ν * (Real.pi + 1 / 2) ≤
          Real.pi / (4 * (Real.pi + 1)) * (Real.pi + 1 / 2) :=
        mul_le_mul_of_nonneg_right hκle (by linarith)
      have h2 : Real.pi / (4 * (Real.pi + 1)) * (Real.pi + 1 / 2) ≤ Real.pi / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
  exact mul_nonneg hs hc

theorem rectangleFactor_mul {r a : ℝ} (ha : 0 < a) :
    rectangleFactor r a * a = min a (2 * r / Real.exp ((17 : ℝ) / 8)) := by
  unfold rectangleFactor
  rw [min_mul_of_nonneg _ _ ha.le, one_mul]
  congr 1
  field_simp

theorem stoppedRate_eq {σ elow ν r : ℝ} (hσ : 0 < σ) (he : 0 < elow) :
    stoppedRate σ elow ν r = min (rectangleAmplitude σ elow (1 / 2)) (2 * r / Real.exp ((17 : ℝ) / 8)) *
      (Real.sinh (rectangleKappa Real.pi ν / 2) * Real.cos (rectangleKappa Real.pi ν * (Real.pi + 1 / 2))) := by
  rw [← rectangleFactor_mul (rectangleAmplitude_pos hσ he)]
  unfold stoppedRate
  ring

/-- The stopped rate increases with the source precision and the central rate. -/
theorem stoppedRate_mono {σ σ' elow ν r r' : ℝ} (hσ : 0 < σ) (hσσ : σ ≤ σ') (he : 0 < elow) (hν : 0 < ν)
    (hr : r ≤ r') : stoppedRate σ elow ν r ≤ stoppedRate σ' elow ν r' := by
  rw [stoppedRate_eq hσ he, stoppedRate_eq (hσ.trans_le hσσ) he]
  apply mul_le_mul_of_nonneg_right _ (stoppedShape_nonneg hν)
  exact min_le_min (rectangleAmplitude_mono hσ he hσσ)
    (div_le_div_of_nonneg_right (by linarith) (Real.exp_pos _).le)

/-- The upgrade rate increases with the source precision and with the two rates at the stopped slope. -/
theorem upgradeRate_mono {m : ℕ} {σ σ' elow ν s : ℝ} {cr cr' : ℝ → ℝ → ℝ} {fr fr' : ℝ → ℝ}
    (hσ : 0 < σ) (hσσ : σ ≤ σ') (he : 0 < elow) (hν : 0 < ν)
    (hcr : cr (stoppedSlope m ν s) (stoppedSlope m ν s) ≤ cr' (stoppedSlope m ν s) (stoppedSlope m ν s))
    (hfr : fr ((1 + stoppedSlope m ν s) * Real.exp 1) ≤ fr' ((1 + stoppedSlope m ν s) * Real.exp 1)) :
    upgradeRate m σ elow ν s cr fr ≤ upgradeRate m σ' elow ν s cr' fr' := by
  unfold upgradeRate
  exact min_le_min (stoppedRate_mono hσ hσσ he hν hcr) hfr

/-! ## The factors -/

theorem sourceRatioComparison_mono {c c' : ℝ} (h : c ≤ c') : sourceRatioComparison c ≤ sourceRatioComparison c' :=
  max_le_max le_rfl (proxyCentralComparison_mono h)

theorem sourceRatioComparison_pos (c : ℝ) : 0 < sourceRatioComparison c :=
  lt_max_of_lt_left proxyFringeComparison_pos

theorem boundedCutoffGtFactor_anti {σ σ' compc compc' comparison comparison' ρ high εs εs' e : ℝ}
    (hρ : 0 < ρ) (hhigh : 0 ≤ high) (hσ : 0 ≤ σ) (hσσ : σ ≤ σ') (hcompc : 0 < compc) (hcc' : compc ≤ compc')
    (hc : 0 < comparison) (hcc : comparison ≤ comparison') (hεs : 0 ≤ εs) (hεε : εs ≤ εs') (he : 0 < e) :
    boundedCutoffGtFactor σ compc' comparison' ρ high εs' e ≤ boundedCutoffGtFactor σ' compc comparison ρ high εs e := by
  unfold boundedCutoffGtFactor
  have hK := cutoffGtSmallConstant_pos (half_pos he)
  have hlog : max 0 (Real.log (compc * comparison / ρ)) ≤ max 0 (Real.log (compc' * comparison' / ρ)) := by
    apply max_le_max le_rfl
    apply Real.log_le_log (by positivity)
    exact div_le_div_of_nonneg_right (mul_le_mul hcc' hcc hc.le (hcompc.trans_le hcc').le) hρ.le
  have hexp : Real.exp (-(2 * (high * max 0 (Real.log (compc' * comparison' / ρ)) + 1))) ≤
      Real.exp (-(2 * (high * max 0 (Real.log (compc * comparison / ρ)) + 1))) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hlog hhigh]
  have hfrac : 1 / (εs' + 2) ≤ 1 / (εs + 2) := one_div_le_one_div_of_le (by linarith) (by linarith)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hσ' : 0 ≤ σ' := hσ.trans hσσ
  exact mul_le_mul (mul_le_mul hσσ (div_le_div_of_nonneg_right hexp (by norm_num)) (by positivity) hσ') hfrac
    (div_nonneg zero_le_one (by linarith)) (mul_nonneg hσ' (by positivity))

theorem boundedCentralJoinFactor_anti {σ σ' comparison comparison' ρ high εs εs' : ℝ}
    (hρ : 0 < ρ) (hhigh : 0 ≤ high) (hσ : 0 ≤ σ) (hσσ : σ ≤ σ') (hc : 0 < comparison)
    (hcc : comparison ≤ comparison') (hεs : 0 ≤ εs) (hεε : εs ≤ εs') :
    boundedCentralJoinFactor σ comparison' ρ high εs' ≤ boundedCentralJoinFactor σ' comparison ρ high εs := by
  unfold boundedCentralJoinFactor
  have hpc : 0 < proxyCentralComparison comparison := proxyCentralComparison_pos hc
  have hlog : max 0 (Real.log (proxyCentralComparison comparison * comparison / ρ)) ≤
      max 0 (Real.log (proxyCentralComparison comparison' * comparison' / ρ)) := by
    apply max_le_max le_rfl
    apply Real.log_le_log (by positivity)
    exact div_le_div_of_nonneg_right (mul_le_mul (proxyCentralComparison_mono hcc) hcc hc.le
      (hpc.trans_le (proxyCentralComparison_mono hcc)).le) hρ.le
  have hexp : Real.exp (-(2 * high * max 0 (Real.log (proxyCentralComparison comparison' * comparison' / ρ)))) ≤
      Real.exp (-(2 * high * max 0 (Real.log (proxyCentralComparison comparison * comparison / ρ)))) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hlog hhigh]
  have hfrac : 1 / (εs' + 2) ≤ 1 / (εs + 2) := one_div_le_one_div_of_le (by linarith) (by linarith)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hσ' : 0 ≤ σ' := hσ.trans hσσ
  exact mul_le_mul (mul_le_mul hσσ (div_le_div_of_nonneg_right hexp (by norm_num)) (by positivity) hσ') hfrac
    (div_nonneg zero_le_one (by linarith)) (mul_nonneg hσ' (by positivity))

/-- The bounded fringe factor increases with the source precision and decreases with the comparison and the sum of
the angle bounds. -/
theorem boundedSlopeFactor_anti {σ σ' comparison comparison' ρ M εs εs' e : ℝ}
    (hρ : 0 < ρ) (hM : 0 ≤ M) (hσ : 0 ≤ σ) (hσσ : σ ≤ σ') (hc : 0 < comparison) (hcc : comparison ≤ comparison')
    (hεs : 0 ≤ εs) (hεε : εs ≤ εs') (he : 0 < e) :
    boundedSlopeFactor σ comparison' ρ M εs' e ≤ boundedSlopeFactor σ' comparison ρ M εs e := by
  unfold boundedSlopeFactor
  exact min_le_min (boundedJoinFactor_anti hρ hM hσ hσσ hc hcc hεs hεε)
    (min_le_min le_rfl (boundedCutoffGtFactor_anti hρ hM hσ hσσ proxyFringeComparison_pos le_rfl hc hcc hεs hεε he))

/-- The bounded central factor increases with the source precision and decreases with the comparison and the sum of
the angle bounds. -/
theorem boundedCentralSlopeFactor_anti {σ σ' comparison comparison' ρ high εs εs' e : ℝ}
    (hρ : 0 < ρ) (hhigh : 0 ≤ high) (hσ : 0 ≤ σ) (hσσ : σ ≤ σ') (hc : 0 < comparison)
    (hcc : comparison ≤ comparison') (hεs : 0 ≤ εs) (hεε : εs ≤ εs') (he : 0 < e) :
    boundedCentralSlopeFactor σ comparison' ρ high εs' e ≤ boundedCentralSlopeFactor σ' comparison ρ high εs e := by
  unfold boundedCentralSlopeFactor
  exact min_le_min (boundedCentralJoinFactor_anti hρ hhigh hσ hσσ hc hcc hεs hεε)
    (min_le_min le_rfl (boundedCutoffGtFactor_anti hρ hhigh hσ hσσ (proxyCentralComparison_pos hc)
      (proxyCentralComparison_mono hcc) hc hcc hεs hεε he))

theorem largeCutoffEqFactor_anti {comparison comparison' ρ acoef Sall : ℝ} (hρ : 0 < ρ) (hacoef : 0 ≤ acoef)
    (hS : 0 ≤ Sall) (hc : 0 < comparison) (hcc : comparison ≤ comparison') :
    largeCutoffEqFactor comparison' ρ acoef Sall ≤ largeCutoffEqFactor comparison ρ acoef Sall := by
  unfold largeCutoffEqFactor
  have hpc : 0 < proxyCentralComparison comparison := proxyCentralComparison_pos hc
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (proxyCentralComparison_mono hcc) (by norm_num))
    (by linarith)

theorem largeCutoffGtFactor_anti {N comparison comparison' ρ acoef Smax : ℝ} (hN : 0 ≤ N) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hacoef : 0 ≤ acoef) (hS : 0 < Smax) (hc : 0 < comparison) (hcc : comparison ≤ comparison') :
    largeCutoffGtFactor N comparison' ρ acoef Smax ≤ largeCutoffGtFactor N comparison ρ acoef Smax := by
  unfold largeCutoffGtFactor
  have hpc : 0 < proxyCentralComparison comparison := proxyCentralComparison_pos hc
  have hpcc := proxyCentralComparison_mono hcc
  have hlog : max 0 (Real.log (proxyCentralComparison comparison * comparison / ρ)) ≤
      max 0 (Real.log (proxyCentralComparison comparison' * comparison' / ρ)) := by
    apply max_le_max le_rfl
    apply Real.log_le_log (by positivity)
    exact div_le_div_of_nonneg_right (mul_le_mul hpcc hcc hc.le (hpc.trans_le hpcc).le) hρ.le
  have hbig : ∀ c, 0 < c → 1 ≤ 2 * Real.exp 1 * proxyCentralComparison c / ρ := by
    intro c _
    have h8 : 8 * Real.exp 2 ≤ proxyCentralComparison c := le_max_right _ _
    have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have he2 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    rw [le_div_iff₀ hρ]
    nlinarith
  have habs : |Real.log (2 * Real.exp 1 * proxyCentralComparison comparison / ρ)| ≤
      |Real.log (2 * Real.exp 1 * proxyCentralComparison comparison' / ρ)| := by
    rw [abs_of_nonneg (Real.log_nonneg (hbig comparison hc)),
      abs_of_nonneg (Real.log_nonneg (hbig comparison' (hc.trans_le hcc)))]
    apply Real.log_le_log (by positivity)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpcc (by positivity)) hρ.le
  apply min_le_min
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hlog hN]
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ hacoef
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hlog habs) hN]

/-- The large factor decreases with the comparison. -/
theorem largeSlopeSourceFactor_anti {N comparison comparison' ρ acoef Sall : ℝ} (hN : 0 ≤ N) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hacoef : 0 ≤ acoef) (hS : 0 ≤ Sall) (hc : 0 < comparison) (hcc : comparison ≤ comparison') :
    largeSlopeSourceFactor N comparison' ρ acoef Sall ≤ largeSlopeSourceFactor N comparison ρ acoef Sall := by
  unfold largeSlopeSourceFactor
  have h1 := largeSlopeFactor_anti hN hρ hc hcc
  exact min_le_min h1 (min_le_min (min_le_min h1 (largeCutoffEqFactor_anti hρ hacoef hS hc hcc))
    (largeCutoffGtFactor_anti hN hρ hρ1 hacoef (by linarith) hc hcc))

/-! ## A smaller central precision -/

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell} {B : CoupledProxyFamily G}

/-- A large-slope central suppression holds at every smaller positive precision. -/
def _root_.Hilbert16.Blueprint.LargeSlopeCentralSuppression.withPrecision (central : LargeSlopeCentralSuppression G B)
    (ν : ℝ) (hν : 0 < ν) (hle : ν ≤ central.precision) : LargeSlopeCentralSuppression G B where
  slopeThreshold := central.slopeThreshold
  slopeThreshold_positive := central.slopeThreshold_positive
  precision := ν
  precision_positive := hν
  far := central.far
  bound := by
    intro i hp z hz hanchor hready hslope
    refine (central.bound i hp z hz hanchor hready hslope).trans (Real.exp_le_exp.mpr ?_)
    have hlt : (A.test i).geometry.commonStart < z.re :=
      (A.test i).commonStart_lt_workingAnchor.trans_le hanchor
    have hlog : 1 < (A.test i).path.referenceLog (previousLevel p hp) z.re :=
      (A.test i).geometry.reference_positive true (previousLevel p hp) (previousLevel p hp) z.re
        (by rw [(A.test i).geometry.common_start]; exact hlt)
    apply neg_le_neg
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right hle (by linarith)

#print axioms stoppedRate_mono
#print axioms upgradeRate_mono
#print axioms boundedSlopeFactor_anti
#print axioms boundedCentralSlopeFactor_anti
#print axioms largeSlopeSourceFactor_anti
#print axioms Hilbert16.Blueprint.LargeSlopeCentralSuppression.withPrecision

end Hilbert16.CleanRoom
