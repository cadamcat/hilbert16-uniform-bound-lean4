import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.GapComparisons
import Hilbert16.Retest.PrefixSupport
/-! # Coverage of the ratio margin of the fringe bands -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

private lemma ratio_pointAt_fst {E : FlagChartExtension D} (P : FlagPresentation E) (j : ℕ)
    (x : ComplexSpace (n + k)) (t : Fin P.count) (h : ¬ P.Early j t) :
    (P.pointAt j x).1 t = P.argument t x := by
  unfold FlagPresentation.pointAt
  simp only [if_neg h]

private lemma ratio_flagFirstIndex_smul {ν : Space m} {c : ℝ} (hc : 0 < c) (j : Fin m)
    (hj : 0 < ν j) (hbefore : ∀ l : Fin m, l < j → ν l = 0) :
    flagFirstIndex (c • ν) = j.val := by
  apply flagFirstIndex_eq_of_leading_local j
  · exact mul_pos hc hj
  · intro l hl
    simp [hbefore l hl]

private lemma ratio_exponent_scalar (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (t : Fin (5 + 6 * m)) (ht : t.val < 5) :
    additiveGeomExponent hmodel X G t = additiveGeomScalarExp hmodel X G t.val := by
  unfold additiveGeomExponent
  rw [dif_pos ht]

private lemma ratio_factor_scalar (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (t : Fin (5 + 6 * m)) (ht : t.val < 5) :
    additiveGeomFactor hmodel X G t = additiveGeomScalarFactor hmodel X G t.val := by
  unfold additiveGeomFactor
  rw [dif_pos ht]

private lemma ratio_argument_eq (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (t : Fin (5 + 6 * m)) (x : ComplexSpace (n + k)) :
    (additiveGeomPresentation hmodel X G).argument t x =
      flagShiftFrom (additiveChartExtension G) 0 (additiveGeomExponent hmodel X G t) x *
        additiveGeomFactor hmodel X G t (complexOrdinaryPart x) := rfl

private lemma ratio_flagShift_zero (E : FlagChartExtension D) (ν : Space m)
    (x : ComplexSpace (n + k)) :
    flagShiftFrom E 0 ν x = Complex.exp (-∑ l : Fin m, (ν l : ℂ) * flagScales E x l) := by
  simp [flagShiftFrom]

private lemma ratio_sum_smul (c : ℝ) (ν : Space m) (s : Fin m → ℂ) :
    ∑ l, ((c • ν) l : ℂ) * s l = (c : ℂ) * ∑ l, (ν l : ℂ) * s l := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

private lemma ratio_sum_sub (ν μ : Space m) (s : Fin m → ℂ) :
    ∑ l, ((ν - μ) l : ℂ) * s l = ∑ l, (ν l : ℂ) * s l - ∑ l, (μ l : ℂ) * s l := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.sub_apply]
  push_cast
  ring

private lemma ratio_argument_HQ (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k)) :
    (additiveGeomPresentation hmodel X G).argument (slotHQ m) x =
      Complex.exp (-(1 / (X.denominator : ℂ)) * outerLeadLog hmodel G x) := by
  have e : additiveGeomExponent hmodel X G (slotHQ m) =
      (1 / (X.denominator : ℝ)) • F.coefficient (additiveOuterLeadNode hmodel G) := by
    rw [ratio_exponent_scalar hmodel X G (slotHQ m) (by simp [slotHQ])]
    rfl
  have f : ∀ w, additiveGeomFactor hmodel X G (slotHQ m) w = Complex.exp
      (-(1 / (X.denominator : ℂ)) * ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
        (additiveChartExtension G).background w (additiveOuterLeadNode hmodel G))) := by
    intro w
    rw [ratio_factor_scalar hmodel X G (slotHQ m) (by simp [slotHQ])]
    rfl
  rw [ratio_argument_eq, e, f, ratio_flagShift_zero, ratio_sum_smul, ← Complex.exp_add]
  congr 1
  unfold outerLeadLog nodeScaleLog
  push_cast
  ring

private lemma ratio_argument_rho (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount)
    (hr : G.clockExpression 0 = .primary r0) (x : ComplexSpace (n + k)) :
    (additiveGeomPresentation hmodel X G).argument (slotRho m) x =
      Complex.exp ((1 / (X.denominator : ℂ)) *
        (innerLeadLog G r0 x - outerLeadLog hmodel G x)) := by
  have eRho : additiveGeomExponent hmodel X G (slotRho m) =
      (1 / (X.denominator : ℝ)) •
        (F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r0))) := by
    rw [ratio_exponent_scalar hmodel X G (slotRho m) (by simp [slotRho])]
    show additiveGeomScalarExp hmodel X G 4 = _
    unfold additiveGeomScalarExp
    simp only [hr]
  have fRho : ∀ w, additiveGeomFactor hmodel X G (slotRho m) w = Complex.exp
      ((1 / (X.denominator : ℂ)) * ((((Real.log ((G.primary r0).coefficient
        (primaryLead (G.primary r0))) - Real.log (additiveOuterLeadCoeff hmodel G) : ℝ)) : ℂ) +
        (additiveChartExtension G).background w (primaryLead (G.primary r0)) -
        (additiveChartExtension G).background w (additiveOuterLeadNode hmodel G))) := by
    intro w
    rw [ratio_factor_scalar hmodel X G (slotRho m) (by simp [slotRho])]
    show additiveGeomScalarFactor hmodel X G 4 w = _
    unfold additiveGeomScalarFactor
    simp only [hr]
  rw [ratio_argument_eq, eRho, fRho, ratio_flagShift_zero, ratio_sum_smul, ratio_sum_sub,
    ← Complex.exp_add]
  congr 1
  simp only [innerLeadLog, outerLeadLog, nodeScaleLog]
  push_cast
  ring

private lemma ratio_norm_chargePower_one (d : ℕ) (hd : 0 < d) (q : ℂ) :
    ‖chargePower d 1 q‖ ^ d = ‖q‖ := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  unfold chargePower
  have hw : (((1 : ℤ) : ℂ) / (d : ℂ)) = (((1 / (d : ℝ)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hw, Complex.norm_cpow_real, ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg _)]
  have h1 : (1 / (d : ℝ)) * (d : ℝ) = 1 := by field_simp
  rw [h1, Real.rpow_one]

private lemma ratio_norm_unitPower (α : ℝ) (θ : ℂ) :
    ‖unitPower α θ‖ = Real.exp (α * Real.log ‖1 + θ‖) := by
  unfold unitPower
  rw [Complex.norm_exp, Complex.re_ofReal_mul, Complex.log_re]

private lemma ratio_unitPower_pow_pos (d : ℕ) (hd : 0 < d) (θ : ℂ) (hB : 0 < ‖1 + θ‖) :
    ‖unitPower (1 / (d : ℝ)) θ‖ ^ d = ‖1 + θ‖ := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [ratio_norm_unitPower, ← Real.exp_nat_mul]
  have h1 : (d : ℝ) * (1 / (d : ℝ) * Real.log ‖1 + θ‖) = Real.log ‖1 + θ‖ := by
    field_simp
  rw [h1, Real.exp_log hB]

private lemma ratio_unitPower_pow_neg (d : ℕ) (hd : 0 < d) (θ : ℂ) (hB : 0 < ‖1 + θ‖) :
    ‖unitPower (-1 / (d : ℝ)) θ‖ ^ d = ‖1 + θ‖⁻¹ := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [ratio_norm_unitPower, ← Real.exp_nat_mul]
  have h1 : (d : ℝ) * (-1 / (d : ℝ) * Real.log ‖1 + θ‖) = -Real.log ‖1 + θ‖ := by
    field_simp
  rw [h1, Real.exp_neg, Real.exp_log hB]

private lemma ratio_norm_HQ (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k)) :
    ‖(additiveGeomPresentation hmodel X G).argument (slotHQ m) x‖ ^ X.denominator =
      Real.exp (-(outerLeadLog hmodel G x).re) := by
  have hd' : (X.denominator : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr X.denominator_pos.ne'
  rw [ratio_argument_HQ, Complex.norm_exp]
  have hc : -(1 / (X.denominator : ℂ)) * outerLeadLog hmodel G x =
      (((-(1 / (X.denominator : ℝ))) : ℝ) : ℂ) * outerLeadLog hmodel G x := by
    push_cast
    ring
  rw [hc, Complex.re_ofReal_mul, ← Real.exp_nat_mul]
  have h1 : (X.denominator : ℝ) * (-(1 / (X.denominator : ℝ)) * (outerLeadLog hmodel G x).re) =
      -(outerLeadLog hmodel G x).re := by
    field_simp
  rw [h1]

private lemma ratio_smallArgs_zero_ordinary (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hc : G.clockExpression 0 = .ordinary v)
    (y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n) :
    additiveSmallArgs hmodel X G y 0 =
      chargePower X.denominator 1 (chartClock0Ord G y.2) * y.1 (slotHQ m) *
        unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G y) := by
  unfold additiveSmallArgs
  simp only [hc]
  rfl

private lemma ratio_margin_ordinary_core (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hc : G.clockExpression 0 = .ordinary v)
    (x : ComplexSpace (n + k)) (y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n)
    (hy2 : y.2 = complexOrdinaryPart x)
    (hHQ : y.1 (slotHQ m) = (additiveGeomPresentation hmodel X G).argument (slotHQ m) x)
    (hθ : ‖additiveThetaQ hmodel G y‖ < 1 / 16)
    (hqre : 0 < (chartClock0Ord G (complexOrdinaryPart x)).re) :
    ‖additiveSmallArgs hmodel X G y 0‖ ^ X.denominator *
        Real.exp (outerLeadLog hmodel G x).re < 16 * ‖chartClock0Val G x‖ := by
  have hB15 : 15 / 16 < ‖1 + additiveThetaQ hmodel G y‖ := by
    have h := norm_sub_le (1 + additiveThetaQ hmodel G y) (additiveThetaQ hmodel G y)
    have e : (1 + additiveThetaQ hmodel G y) - additiveThetaQ hmodel G y = 1 := by ring
    rw [e, norm_one] at h
    linarith
  have hB : 0 < ‖1 + additiveThetaQ hmodel G y‖ := by linarith
  have hq_norm : 0 < ‖chartClock0Ord G (complexOrdinaryPart x)‖ :=
    norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_re] at hqre; exact lt_irrefl _ hqre)
  have hval : ‖chartClock0Val G x‖ = ‖chartClock0Ord G (complexOrdinaryPart x)‖ := by
    rw [chartClock0Val_ordinary G hc x]
  rw [ratio_smallArgs_zero_ordinary hmodel X G hc y, hy2, hHQ, hval]
  simp only [norm_mul, mul_pow]
  rw [ratio_norm_chargePower_one X.denominator X.denominator_pos,
    ratio_norm_HQ hmodel X G x, ratio_unitPower_pow_neg X.denominator X.denominator_pos _ hB]
  have hBinv : (‖1 + additiveThetaQ hmodel G y‖)⁻¹ < 16 := by
    have key : (‖1 + additiveThetaQ hmodel G y‖)⁻¹ * ‖1 + additiveThetaQ hmodel G y‖ = 1 :=
      inv_mul_cancel₀ hB.ne'
    nlinarith [key, hB15, inv_pos.mpr hB]
  have e1 : Real.exp (-(outerLeadLog hmodel G x).re) * Real.exp (outerLeadLog hmodel G x).re = 1 := by
    rw [← Real.exp_add]
    simp
  have e2 : ‖chartClock0Ord G (complexOrdinaryPart x)‖ *
      Real.exp (-(outerLeadLog hmodel G x).re) * (‖1 + additiveThetaQ hmodel G y‖)⁻¹ *
        Real.exp (outerLeadLog hmodel G x).re =
      ‖chartClock0Ord G (complexOrdinaryPart x)‖ * (‖1 + additiveThetaQ hmodel G y‖)⁻¹ := by
    linear_combination ‖chartClock0Ord G (complexOrdinaryPart x)‖ *
      (‖1 + additiveThetaQ hmodel G y‖)⁻¹ * e1
  rw [e2]
  nlinarith [mul_lt_mul_of_pos_left hBinv hq_norm]

private lemma ratio_smallArgs_zero_primary (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n) :
    additiveSmallArgs hmodel X G y 0 =
      y.1 (slotRho m) * unitPower (1 / (X.denominator : ℝ)) (additiveThetaInner G y) *
        unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G y) := by
  unfold additiveSmallArgs
  simp only [hc]
  rfl

private lemma ratio_norm_rho_pow (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount)
    (hc : G.clockExpression 0 = .primary r0) (x : ComplexSpace (n + k)) :
    ‖(additiveGeomPresentation hmodel X G).argument (slotRho m) x‖ ^ X.denominator =
      Real.exp ((innerLeadLog G r0 x).re - (outerLeadLog hmodel G x).re) := by
  have hd' : (X.denominator : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr X.denominator_pos.ne'
  rw [ratio_argument_rho hmodel X G r0 hc x, Complex.norm_exp]
  have hc' : (1 / (X.denominator : ℂ)) *
      (innerLeadLog G r0 x - outerLeadLog hmodel G x) =
      (((1 / (X.denominator : ℝ)) : ℝ) : ℂ) *
        (innerLeadLog G r0 x - outerLeadLog hmodel G x) := by
    push_cast
    ring
  rw [hc', Complex.re_ofReal_mul, Complex.sub_re, ← Real.exp_nat_mul]
  have h1 : (X.denominator : ℝ) * (1 / (X.denominator : ℝ) *
      ((innerLeadLog G r0 x).re - (outerLeadLog hmodel G x).re)) =
      (innerLeadLog G r0 x).re - (outerLeadLog hmodel G x).re := by
    field_simp
  rw [h1]

private lemma ratio_primary_algebra (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (x : ComplexSpace (n + k)) (y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n)
    (hRho : y.1 (slotRho m) = (additiveGeomPresentation hmodel X G).argument (slotRho m) x)
    (hθq : ‖additiveThetaInner G y‖ < 1 / 16)
    (hθQ : ‖additiveThetaQ hmodel G y‖ < 1 / 16) :
    ‖additiveSmallArgs hmodel X G y 0‖ ^ X.denominator *
        Real.exp (outerLeadLog hmodel G x).re =
      Real.exp (innerLeadLog G r0 x).re *
        (‖1 + additiveThetaInner G y‖ * ‖1 + additiveThetaQ hmodel G y‖⁻¹) := by
  have hBQ : 15 / 16 < ‖1 + additiveThetaQ hmodel G y‖ := by
    have h := norm_sub_le (1 + additiveThetaQ hmodel G y) (additiveThetaQ hmodel G y)
    have e : (1 + additiveThetaQ hmodel G y) - additiveThetaQ hmodel G y = 1 := by ring
    rw [e, norm_one] at h
    linarith
  have hBq : 15 / 16 < ‖1 + additiveThetaInner G y‖ := by
    have h := norm_sub_le (1 + additiveThetaInner G y) (additiveThetaInner G y)
    have e : (1 + additiveThetaInner G y) - additiveThetaInner G y = 1 := by ring
    rw [e, norm_one] at h
    linarith
  have hB : 0 < ‖1 + additiveThetaQ hmodel G y‖ := by linarith
  have hBq' : 0 < ‖1 + additiveThetaInner G y‖ := by linarith
  rw [ratio_smallArgs_zero_primary hmodel X G hc y, hRho]
  simp only [norm_mul, mul_pow]
  rw [ratio_norm_rho_pow hmodel X G r0 hc x,
    ratio_unitPower_pow_pos X.denominator X.denominator_pos _ hBq',
    ratio_unitPower_pow_neg X.denominator X.denominator_pos _ hB]
  have e : Real.exp ((innerLeadLog G r0 x).re - (outerLeadLog hmodel G x).re) *
      Real.exp (outerLeadLog hmodel G x).re = Real.exp (innerLeadLog G r0 x).re := by
    rw [← Real.exp_add]
    ring_nf
  linear_combination (‖1 + additiveThetaInner G y‖ * ‖1 + additiveThetaQ hmodel G y‖⁻¹) * e

private lemma ratio_exp_innerLead (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount)
    (x : ComplexSpace (n + k))
    (hA1 : 0 < (G.primary r0).coefficient (primaryLead (G.primary r0))) :
    Real.exp (innerLeadLog G r0 x).re =
      (G.primary r0).coefficient (primaryLead (G.primary r0)) *
        Real.exp (nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0)) x).re := by
  dsimp only [innerLeadLog]
  rw [Complex.add_re, Complex.ofReal_re, Real.exp_add, Real.exp_log hA1]

private lemma ratio_primary_final (A1 N A B qn : ℝ) (hA1 : 0 < A1) (hN : 0 < N)
    (_hA0 : 0 ≤ A) (hA : A ≤ 2) (hB : 15 / 16 < B) (hq : A1 * N / 2 ≤ qn) :
    A1 * N * (A * B⁻¹) < 16 * qn := by
  have hBpos : 0 < B := by linarith
  have hBinv : B⁻¹ ≤ 2 := by
    have key : B⁻¹ * B = 1 := inv_mul_cancel₀ hBpos.ne'
    nlinarith [key, inv_pos.mpr hBpos]
  have hAB : A * B⁻¹ ≤ 4 := by
    have := mul_le_mul hA hBinv (inv_pos.mpr hBpos).le (by norm_num)
    linarith
  have hpos : 0 < A1 * N := mul_pos hA1 hN
  nlinarith [mul_le_mul_of_nonneg_left hAB hpos.le]

private lemma ratio_exponent_HQ (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) :
    additiveGeomExponent hmodel X G (slotHQ m) =
      (1 / (X.denominator : ℝ)) • F.coefficient (additiveOuterLeadNode hmodel G) := by
  rw [ratio_exponent_scalar hmodel X G (slotHQ m) (by simp [slotHQ])]
  rfl

private lemma ratio_exponent_rho (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount)
    (hr : G.clockExpression 0 = .primary r0) :
    additiveGeomExponent hmodel X G (slotRho m) =
      (1 / (X.denominator : ℝ)) •
        (F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r0))) := by
  rw [ratio_exponent_scalar hmodel X G (slotRho m) (by simp [slotRho])]
  show additiveGeomScalarExp hmodel X G 4 = _
  unfold additiveGeomScalarExp
  simp only [hr]

private lemma ratio_norm_one_add_le (θ : ℂ) (h : ‖θ‖ < 1 / 16) : ‖1 + θ‖ ≤ 2 := by
  have := norm_add_le (1 : ℂ) θ
  rw [norm_one] at this
  linarith

private lemma ratio_norm_one_add_gt (θ : ℂ) (h : ‖θ‖ < 1 / 16) : 15 / 16 < ‖1 + θ‖ := by
  have h1 := norm_sub_le (1 + θ) θ
  have e : (1 + θ) - θ = 1 := by ring
  rw [e, norm_one] at h1
  linarith

private lemma ratio_norm_add_ge (a b : ℂ) : ‖a‖ - ‖b‖ ≤ ‖a + b‖ := by
  have h := norm_sub_norm_le a (-b)
  rw [norm_neg, sub_neg_eq_add] at h
  exact h

private lemma ratio_primary_sum_lower (Z : Fin m → ℂ) (c : Fin m → ℝ) (l : Fin m)
    (hlow : ∀ u, u < l → c u = 0) (A1 : ℝ) (hA1 : 0 < A1) (hcl : c l = A1)
    (c0 : ℝ) (hc0pos : 0 < c0)
    (hc0 : c0 * (4 * ((∑ u, |c u|) * Real.exp 2 + 1)) = A1)
    (lam Lr : Fin m → ℝ) (hn : ∀ u, ‖Z u‖ = Real.exp (lam u))
    (hang : ∀ u, l ≤ u → |lam u - Lr u| ≤ 1)
    (hgap : ∀ u, l < u → -Real.log c0 ≤ Lr l - Lr u)
    (qord : ℂ) (Kq : ℝ) (hqord : ‖qord‖ ≤ Kq)
    (hLl : 1 + Real.log (4 * Kq / A1 + 1) ≤ Lr l) :
    A1 * Real.exp (lam l) / 2 ≤ ‖(∑ u, (c u : ℂ) * Z u) + qord‖ := by
  set S : ℝ := ∑ u, |c u| with hS
  have hKq0 : 0 ≤ Kq := le_trans (norm_nonneg _) hqord
  -- the ordinary part is at most a quarter of `A₁ e^{λ_l}`
  have hKq : 4 * Kq ≤ A1 * Real.exp (lam l) := by
    have h1 : Real.log (4 * Kq / A1 + 1) ≤ lam l := by
      have h := (abs_le.mp (hang l le_rfl)).1
      linarith
    have h2 : 4 * Kq / A1 + 1 ≤ Real.exp (lam l) := by
      have h := Real.exp_le_exp.mpr h1
      rwa [Real.exp_log (by positivity)] at h
    have h3 : 4 * Kq / A1 ≤ Real.exp (lam l) := by linarith
    have h4 := (div_le_iff₀ hA1).mp h3
    linarith [mul_comm A1 (Real.exp (lam l))]
  -- each later term is at most `e^{λ_l} e² c₀` times its coefficient
  have hZu : ∀ u, l < u → ‖Z u‖ ≤ Real.exp (lam l) * (Real.exp 2 * c0) := by
    intro u hlu
    rw [hn u]
    have hu := abs_le.mp (hang u hlu.le)
    have hl := abs_le.mp (hang l le_rfl)
    have hg := hgap u hlu
    have key : lam u ≤ lam l + (Real.log c0 + 2) := by linarith [hu.2, hl.1]
    calc Real.exp (lam u) ≤ Real.exp (lam l + (Real.log c0 + 2)) := Real.exp_le_exp.mpr key
      _ = Real.exp (lam l) * (Real.exp 2 * c0) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log hc0pos]
        ring
  have hterm : ∀ u ∈ Finset.univ.erase l,
      ‖(c u : ℂ) * Z u‖ ≤ |c u| * (Real.exp (lam l) * (Real.exp 2 * c0)) := by
    intro u hu
    have hne : u ≠ l := (Finset.mem_erase.mp hu).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [hlow u hlt]
      simp
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hZu u hgt) (abs_nonneg _)
  have hK0 : 0 ≤ Real.exp (lam l) * (Real.exp 2 * c0) := by positivity
  have hR : ‖∑ u ∈ Finset.univ.erase l, (c u : ℂ) * Z u‖ ≤
      S * (Real.exp (lam l) * (Real.exp 2 * c0)) := by
    calc ‖∑ u ∈ Finset.univ.erase l, (c u : ℂ) * Z u‖
        ≤ ∑ u ∈ Finset.univ.erase l, ‖(c u : ℂ) * Z u‖ := norm_sum_le _ _
      _ ≤ ∑ u ∈ Finset.univ.erase l, |c u| * (Real.exp (lam l) * (Real.exp 2 * c0)) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ u, |c u| * (Real.exp (lam l) * (Real.exp 2 * c0)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun u _ _ => mul_nonneg (abs_nonneg _) hK0)
      _ = S * (Real.exp (lam l) * (Real.exp 2 * c0)) := by rw [hS, Finset.sum_mul]
  -- the smallness of the later terms: `S e² c₀ ≤ A₁ / 4`
  have hSK : S * (Real.exp (lam l) * (Real.exp 2 * c0)) ≤ A1 * Real.exp (lam l) / 4 := by
    have e1 : A1 * Real.exp (lam l) / 4 =
        c0 * (S * Real.exp 2) * Real.exp (lam l) + c0 * Real.exp (lam l) := by
      rw [← hc0, hS]
      ring
    have hc0N : 0 ≤ c0 * Real.exp (lam l) := by positivity
    rw [e1]
    nlinarith [hc0N]
  have hsplit : ∑ u, (c u : ℂ) * Z u =
      (c l : ℂ) * Z l + ∑ u ∈ Finset.univ.erase l, (c u : ℂ) * Z u :=
    (Finset.add_sum_erase Finset.univ (fun u => (c u : ℂ) * Z u) (Finset.mem_univ l)).symm
  have hcl_Z : ‖(c l : ℂ) * Z l‖ = A1 * Real.exp (lam l) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hcl, abs_of_pos hA1, hn l]
  have hsumlow : A1 * Real.exp (lam l) - A1 * Real.exp (lam l) / 4 ≤ ‖∑ u, (c u : ℂ) * Z u‖ := by
    rw [hsplit]
    have h := ratio_norm_add_ge ((c l : ℂ) * Z l) (∑ u ∈ Finset.univ.erase l, (c u : ℂ) * Z u)
    rw [hcl_Z] at h
    have hR' : -(A1 * Real.exp (lam l) / 4) ≤ -‖∑ u ∈ Finset.univ.erase l, (c u : ℂ) * Z u‖ := by
      linarith
    linarith
  have htri := norm_sub_le ((∑ u, (c u : ℂ) * Z u) + qord) qord
  rw [add_sub_cancel_right] at htri
  linarith

/- Proof sketch ([critical]; as `prefixExtra_coverage`, `PrefixValues.lean`, whose thresholds and
estimates it reuses). Write `x := T.input z`, `P := additiveGeomPresentation hmodel X G`,
`y := P.pointAt j x`. The slots of `ζ₀` (`additiveSmallArgs`, `PrefixShiftsBase.lean`):
* ordinary inner clock (`j ≤ s`): `ζ₀(y) = q_ord^{1/d} · h_Q · (1+Θ_Q(y))^{-1/d}` with `h_Q` not early
  (first index `s`), `h_Q = exp (-(1/d) outerLeadLog x)` (`additiveGeom_argument_formulas`,
  `Pending/PrefixLeadJets/GeomArguments.lean`, or directly from `additiveGeomExponent`,
  `additiveGeomFactor`), so `‖ζ₀‖^d e^{Re L} = ‖q_ord‖ / ‖1 + Θ_Q(y)‖ < (16/15) ‖q‖`
  (`‖Θ_Q(y)‖ < 1/16`: `y ∈ P.room`; `q = chartClock0Val G x = q_ord`, `chartClock0Val_ordinary`); no
  threshold is needed (`Hr := ⟨[]⟩`);
* primary inner clock (`j ≤ min l r`): `ζ₀(y) = ρ · (1+Θ_q(y))^{1/d} (1+Θ_Q(y))^{-1/d}` with `ρ` not
  early (first index `r`), `ρ = exp ((1/d)(innerLeadLog x − outerLeadLog x))`, so
  `‖ζ₀‖^d e^{Re L} = e^{Re innerLeadLog x} ‖1+Θ_q(y)‖/‖1+Θ_Q(y)‖ < (17/15) e^{Re innerLeadLog x}`, and
  `chartClock0Val G x = e^{innerLeadLog x} (1 + Θ_q(geomPoint x))` (`one_add_additiveThetaInner_geomPoint`,
  `Pending/PrefixLeadJets/ThetaInnerPoint.lean`). It remains `‖Θ_q(geomPoint x)‖ ≤ 1/2`, i.e. the
  inner clock is at least half its leading term `A₁ Z_l` on the test fringe of band `j ≤ l`: as in
  `prefixExtra_coverage` (primary branch: `chart_primary_norm_le` gives the upper bound
  `‖q‖ ≤ (C + K + 1) e^{L_l}`); for the lower bound use the gap comparisons
  `(gapExpression l u, log (4 C_P) )` for `u > l` and the logarithm comparison of `l` (so the later
  terms `A_u Z_u` and the ordinary part are at most `1/4` of `A₁ ‖Z_l‖`), with `error ≤ 1`
  (`chart_primary_dominance`-style; `additive_innerUnit_of_scales`, `Pending/PrefixLeadJets/InnerUnit.lean`,
  is the same estimate with scale hypotheses). Collect these comparisons in `Hr`.
Source: `02-flags.tex:581–634`; `06-additive.tex:1211–1252,1321–1335`. -/
/-- The ratio margin holds at the test inputs of the fringe bands beyond a threshold of chart
comparisons. Source: `02-flags.tex:581–634`; `06-additive.tex:1211–1252,1321–1335`. -/
theorem additivePrefix_ratioMargin_coverage (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (W_work : PacketRequest m n k b)
    (hord_target : ∀ (T : PacketTest F n b W_work) sign (j : Fin m) z,
      z ∈ (T.geometry.room sign j).domain → T.ordinary.value z ∈ additiveOrdTarget X G)
    (hw_dep : ∀ u : Fin m, ∀ hu : u ∉ Set.range F.freeNode,
      dominanceSideWeight (F.coefficient u)
        ⟨flagFirstIndex (F.coefficient u),
          flagFirstIndex_lt_of_pos_local (dependent_coeff_pos_local hu).1⟩ ≤
      W_work.minimumSideWeight)
    (hw_inner : ∀ r0 : Fin G.primaryCount, ∀ hc : G.clockExpression 0 = .primary r0,
      dominanceSideWeight (G.primary r0).coefficient (primaryLead (G.primary r0)) ≤
        W_work.minimumSideWeight ∧
      dominanceSideWeight
        (F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r0)))
        ⟨flagFirstIndex
          (F.coefficient (additiveOuterLeadNode hmodel G) -
            F.coefficient (primaryLead (G.primary r0))),
          flagFirstIndex_lt_of_pos_local (inner_retirement_order_local hmodel G hc).2.1⟩ ≤
        W_work.minimumSideWeight)
    (M : ℝ) (p : ℕ) (ε : VanishingModulus) :
    ∃ Hr : RateThreshold m, (∀ e ∈ Hr.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W_work, ChartTestRooms (additiveChartExtension G) T →
        T.geometry.constant ≤ M → T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
        (∀ u, T.geometry.error.value u ≤ ε.value u) →
        ∀ sign (j : Fin m) z, (additiveOuterLeadNode hmodel G).val < j.val →
          z ∈ (T.geometry.room sign j).domain →
          T.input z ∈ (additiveGeomPresentation hmodel X G).extractDomain j.val →
          additiveFringeBand hmodel G j.val → Hr.Ready T.path z.re →
          additiveRatioMargin hmodel X G j.val (T.input z) := by
  cases hc0 : G.clockExpression 0 with
  | ordinary v =>
      refine ⟨⟨[]⟩, fun e he => by simp at he, ?_⟩
      intro T _hT _hM _hp_buf _hp_poly herr sign j z _hij hz hextract hfr _hr
      have htarget := hord_target T sign j z hz
      have hord_eq := complexOrdinaryPart_test_input_local T z
      have hqre : 0 < (chartClock0Ord G (complexOrdinaryPart (T.input z))).re := by
        rw [hord_eq]
        have hM := htarget.2.2.2.2
        rw [hc0] at hM
        have := X.threshold_large
        have hvpos := (ordinary_innerClock_mem_innerRoom X G hc0 D.ordinary_contains).2.1
        linarith [hM.1]
      have hfr' : j.val ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) := by
        have h := hfr
        unfold additiveFringeBand at h
        rw [hc0] at h
        exact h
      have hi_nf : additiveOuterLeadNode hmodel G ∉ Set.range F.freeNode :=
        primaryLead_not_free_local (G.primary (additiveOuterPrimaryIndex hmodel G))
      have hs_pos := (dependent_coeff_pos_local hi_nf).1
      let s_idx : Fin m := ⟨flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)),
        flagFirstIndex_lt_of_pos_local hs_pos⟩
      have hFi_s : 0 < F.coefficient (additiveOuterLeadNode hmodel G) s_idx :=
        flagFirstIndex_pos_local hs_pos
      have hFi_low : ∀ u : Fin m, u < s_idx → F.coefficient (additiveOuterLeadNode hmodel G) u = 0 :=
        fun u hu => flagFirstIndex_zero_of_lt_local u.isLt hu
      have hdpos : (0 : ℝ) < 1 / (X.denominator : ℝ) :=
        div_pos one_pos (Nat.cast_pos.mpr X.denominator_pos)
      have hnotE : ¬ (additiveGeomPresentation hmodel X G).Early j.val (slotHQ m) := by
        intro hE
        unfold FlagPresentation.Early at hE
        change flagFirstIndex (additiveGeomExponent hmodel X G (slotHQ m)) < j.val at hE
        rw [ratio_exponent_HQ hmodel X G, ratio_flagFirstIndex_smul hdpos s_idx hFi_s hFi_low] at hE
        exact (not_lt.mpr hfr') hE
      have hHQ : ((additiveGeomPresentation hmodel X G).pointAt j.val (T.input z)).1 (slotHQ m) =
          (additiveGeomPresentation hmodel X G).argument (slotHQ m) (T.input z) :=
        ratio_pointAt_fst (additiveGeomPresentation hmodel X G) j.val (T.input z) (slotHQ m) hnotE
      have hroom : (additiveGeomPresentation hmodel X G).pointAt j.val (T.input z) ∈
          additiveGeomRoom hmodel X G := hextract.2
      have hθQ : ‖additiveThetaQ hmodel G ((additiveGeomPresentation hmodel X G).pointAt j.val (T.input z))‖ < 1 / 16 :=
        hroom.2.1
      unfold additiveRatioMargin
      exact ratio_margin_ordinary_core hmodel X G hc0 (T.input z)
        ((additiveGeomPresentation hmodel X G).pointAt j.val (T.input z)) rfl hHQ hθQ hqre
  | primary r0 =>
      obtain ⟨u₁, hu₁⟩ : ∃ u₁, ∀ u ≥ u₁, ε.value u ≤ 1 :=
        Filter.mem_atTop_sets.mp (ε.tends_zero (Iic_mem_nhds zero_lt_one))
      have hm : 0 < m := additiveMap_nodes_pos hmodel G
      let last : Fin m := ⟨m - 1, by omega⟩
      let Kq : ℝ := |(clockOrdinaryPart_local (G.clockExpression 0)) b| + 1
      let c0 : ℝ := (G.primary r0).coefficient (primaryLead (G.primary r0)) /
        (4 * ((∑ u : Fin m, |(G.primary r0).coefficient u|) * Real.exp 2 + 1))
      have hcc_den : 0 < 4 * ((∑ u : Fin m, |(G.primary r0).coefficient u|) * Real.exp 2 + 1) := by
        positivity
      have hcc_pos : 0 < c0 :=
        div_pos (Classical.choose_spec (G.primary r0).positive_leading).1 hcc_den
      have hcc_eq : c0 * (4 * ((∑ u : Fin m, |(G.primary r0).coefficient u|) * Real.exp 2 + 1)) =
          (G.primary r0).coefficient (primaryLead (G.primary r0)) :=
        div_mul_cancel₀ _ hcc_den.ne'
      let Tl : ℝ := 1 + Real.log (4 * Kq / (G.primary r0).coefficient (primaryLead (G.primary r0)) + 1)
      let H : RateThreshold m := ⟨(.logarithm (primaryLead (G.primary r0)), Tl) ::
        (.logarithm last, Real.exp u₁) :: allGapComparisons m (-Real.log c0)⟩
      refine ⟨H, ?_, ?_⟩
      · intro e he
        simp only [H, List.mem_cons] at he
        rcases he with rfl | rfl | he_gap
        · exact Or.inl ⟨primaryLead (G.primary r0), rfl⟩
        · exact Or.inl ⟨last, rfl⟩
        · obtain ⟨a', b', hab, rfl⟩ := mem_allGapComparisons.mp he_gap
          exact Or.inr ⟨a', b', hab, rfl⟩
      intro T hT _hM _hp_buf _hp_poly herr sign j z _hij hz hextract hfr hr
      have hl_nf : primaryLead (G.primary r0) ∉ Set.range F.freeNode :=
        primaryLead_not_free_local (G.primary r0)
      have hA1 : 0 < (G.primary r0).coefficient (primaryLead (G.primary r0)) :=
        (Classical.choose_spec (G.primary r0).positive_leading).1
      have hP0_low : ∀ u, u < primaryLead (G.primary r0) → (G.primary r0).coefficient u = 0 :=
        (Classical.choose_spec (G.primary r0).positive_leading).2
      have hdiff_pos := (inner_retirement_order_local hmodel G hc0).2.1
      let r_idx : Fin m := ⟨flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))), flagFirstIndex_lt_of_pos_local hdiff_pos⟩
      have hd_r : 0 < (F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r0))) r_idx :=
        flagFirstIndex_pos_local hdiff_pos
      have hd_low : ∀ u : Fin m, u < r_idx → (F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r0))) u = 0 :=
        fun u hu => flagFirstIndex_zero_of_lt_local u.isLt hu
      have hdpos : (0 : ℝ) < 1 / (X.denominator : ℝ) :=
        div_pos one_pos (Nat.cast_pos.mpr X.denominator_pos)
      have hjmin : j.val ≤ min (primaryLead (G.primary r0)).val
          (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
            F.coefficient (primaryLead (G.primary r0)))) := by
        have h := hfr
        unfold additiveFringeBand at h
        rw [hc0] at h
        exact h
      have hjl : j ≤ primaryLead (G.primary r0) :=
        Fin.le_def.mpr (le_trans hjmin (Nat.min_le_left _ _))
      have hjr : j.val ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r0))) :=
        le_trans hjmin (Nat.min_le_right _ _)
      have hnotRho : ¬ (additiveGeomPresentation hmodel X G).Early j.val (slotRho m) := by
        intro hE
        unfold FlagPresentation.Early at hE
        change flagFirstIndex (additiveGeomExponent hmodel X G (slotRho m)) < j.val at hE
        rw [ratio_exponent_rho hmodel X G r0 hc0,
          ratio_flagFirstIndex_smul hdpos r_idx hd_r hd_low] at hE
        exact (not_lt.mpr hjr) hE
      have hroom : (additiveGeomPresentation hmodel X G).pointAt j.val (T.input z) ∈
          additiveGeomRoom hmodel X G := hextract.2
      have hθQ := hroom.2.1
      have hθq := hroom.2.2.1
      have hRho : ((additiveGeomPresentation hmodel X G).pointAt j.val (T.input z)).1 (slotRho m) =
          (additiveGeomPresentation hmodel X G).argument (slotRho m) (T.input z) :=
        ratio_pointAt_fst (additiveGeomPresentation hmodel X G) j.val (T.input z) (slotRho m) hnotRho
      have hord_eq := complexOrdinaryPart_test_input_local T z
      have hbg := hT.1 sign j z hz
      have htarget := hord_target T sign j z hz
      have hq_ord_le : ‖chartClock0Ord G (T.ordinary.value z)‖ ≤ Kq :=
        htarget.2.2.1.le
      have hval1 : chartClock0Val G (T.input z) =
          (∑ u : Fin m, (G.primary r0).coefficient u *
            flagScales (additiveChartExtension G) (T.input z) u) +
            chartClock0Ord G (T.ordinary.value z) := by
        rw [chartClock0Val_eq_sum, hc0, hord_eq]
        rfl
      have hsum : (∑ u : Fin m, (G.primary r0).coefficient u *
            flagScales (additiveChartExtension G) (T.input z) u) =
          ∑ u : Fin m, (G.primary r0).coefficient u *
            (T.geometry.determination sign j).scale u z :=
        Finset.sum_congr rfl fun u _ => by
          rw [flagScales_input_eq_scale_local (additiveChartExtension G) T hz hbg u]
      have hval : chartClock0Val G (T.input z) =
          (∑ u : Fin m, (G.primary r0).coefficient u *
            (T.geometry.determination sign j).scale u z) +
            chartClock0Ord G (T.ordinary.value z) := by
        rw [hval1, hsum]
      have hn : ∀ u, ‖(T.geometry.determination sign j).scale u z‖ =
          Real.exp (((T.geometry.determination sign j).logarithm u z).re) := by
        intro u
        dsimp [BandDetermination.scale]
        exact Complex.norm_exp _
      have hnode : nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0))
          (T.input z) = (T.geometry.determination sign j).logarithm
            (primaryLead (G.primary r0)) z := by
        unfold nodeScaleLog
        rw [hord_eq, ← hbg (primaryLead (G.primary r0))]
        have hsum_eq : (∑ v : Fin m, (F.coefficient (primaryLead (G.primary r0)) v : ℂ) *
            flagScales (additiveChartExtension G) (T.input z) v) =
            ∑ v : Fin m, (F.coefficient (primaryLead (G.primary r0)) v : ℂ) *
              Complex.exp ((T.geometry.determination sign j).logarithm v z) := by
          apply Finset.sum_congr rfl
          intro v _
          rw [flagScales_input_eq_scale_local (additiveChartExtension G) T hz hbg v,
            BandDetermination.scale]
        rw [hsum_eq]
        exact ((T.geometry.determination sign j).dependency_identity z
          (T.geometry.domain_inside sign j hz) (primaryLead (G.primary r0)) hl_nf).symm
      have hgap : ∀ u : Fin m, primaryLead (G.primary r0) < u →
          -Real.log c0 ≤ T.path.referenceLog (primaryLead (G.primary r0)) z.re -
            T.path.referenceLog u z.re := by
        intro u hlu
        have hmem : (gapExpression (primaryLead (G.primary r0)) u, -Real.log c0) ∈
            allGapComparisons m (-Real.log c0) :=
          mem_allGapComparisons.mpr ⟨primaryLead (G.primary r0), u, hlu, rfl⟩
        have h3 := hr (gapExpression (primaryLead (G.primary r0)) u, -Real.log c0)
          (by simp [H, hmem])
        change -Real.log c0 ≤ T.path.referenceLog (primaryLead (G.primary r0)) z.re +
          -1 * T.path.referenceLog u z.re at h3
        linarith
      have hLl : Tl ≤ T.path.referenceLog (primaryLead (G.primary r0)) z.re := by
        have h := hr (.logarithm (primaryLead (G.primary r0)), Tl) (by simp [H])
        change Tl ≤ T.path.referenceLog (primaryLead (G.primary r0)) z.re at h
        exact h
      have hstart : T.path.start < z.re := by
        have h1 := hz.1
        rw [T.geometry.common_start] at h1
        exact lt_of_le_of_lt T.geometry.path_start h1
      have hlast : T.path.smallestNode = last := by
        apply Fin.ext
        have := T.path.smallest_last
        simp only [last]
        omega
      have hu₁_le : u₁ ≤ z.re := by
        have h2 := hr (.logarithm last, Real.exp u₁) (by simp [H])
        change Real.exp u₁ ≤ T.path.referenceLog last z.re at h2
        rwa [← hlast, T.path.smallest_log z.re hstart, Real.exp_le_exp] at h2
      have herr1 : T.geometry.error.value z.re ≤ 1 := (herr z.re).trans (hu₁ z.re hu₁_le)
      have hangle : ∀ u : Fin m, primaryLead (G.primary r0) ≤ u →
          |((T.geometry.determination sign j).logarithm u z).re -
            T.path.referenceLog u z.re| ≤ 1 := by
        intro u hlu
        exact (T.geometry.angular_real sign j u z (le_trans hjl hlu) hz).trans herr1
      have hqlow : (G.primary r0).coefficient (primaryLead (G.primary r0)) *
          Real.exp (((T.geometry.determination sign j).logarithm
            (primaryLead (G.primary r0)) z).re) / 2 ≤
          ‖chartClock0Val G (T.input z)‖ := by
        rw [hval]
        exact ratio_primary_sum_lower (fun u => (T.geometry.determination sign j).scale u z)
          (fun u => (G.primary r0).coefficient u) (primaryLead (G.primary r0))
          (fun u hu => hP0_low u hu) _ hA1 rfl c0 hcc_pos hcc_eq
          (fun u => ((T.geometry.determination sign j).logarithm u z).re)
          (fun u => T.path.referenceLog u z.re) hn hangle hgap
          (chartClock0Ord G (T.ordinary.value z)) Kq hq_ord_le hLl
      have hA : ‖1 + additiveThetaInner G ((additiveGeomPresentation hmodel X G).pointAt
          j.val (T.input z))‖ ≤ 2 := ratio_norm_one_add_le _ hθq
      have hB : 15 / 16 < ‖1 + additiveThetaQ hmodel G ((additiveGeomPresentation hmodel X G).pointAt
          j.val (T.input z))‖ := ratio_norm_one_add_gt _ hθQ
      unfold additiveRatioMargin
      rw [ratio_primary_algebra hmodel X G hc0 (T.input z)
        ((additiveGeomPresentation hmodel X G).pointAt j.val (T.input z)) hRho hθq hθQ,
        ratio_exp_innerLead G r0 (T.input z) hA1, hnode]
      exact ratio_primary_final _ _ _ _ _ hA1 (Real.exp_pos _) (norm_nonneg _) hA hB hqlow

end Hilbert16.AdditiveA
