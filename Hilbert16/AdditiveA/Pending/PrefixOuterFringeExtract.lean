import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.FrozenOuterFringeBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.RetainedLogMotion
import Hilbert16.AdditiveA.Pending.PrefixWeightedScaleBase
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-! # Extraction of frozen outer fringe kernels under the ratio cap -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

private theorem ratioFringe_argument_eq (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (t : Fin (5 + 6 * m)) (x : ComplexSpace (n + k)) :
    (additiveGeomPresentation hmodel X G).argument t x =
      Complex.exp (-∑ v : Fin m, (additiveGeomExponent hmodel X G t v : ℂ) *
        flagScales (additiveChartExtension G) x v) *
        additiveGeomFactor hmodel X G t (complexOrdinaryPart x) := by
  unfold FlagPresentation.argument flagShiftFrom
  simp only [Nat.zero_le, ↓reduceIte]

private theorem ratioFringe_exponent_slotRho (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) {r0 : Fin G.primaryCount}
    (hc : G.clockExpression 0 = .primary r0) :
    additiveGeomExponent hmodel X G (slotRho m) =
      (1 / (X.denominator : ℝ)) •
        (F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r0))) := by
  unfold additiveGeomExponent
  simp only [slotRho, additiveGeomScalarExp, hc]
  simp

private theorem ratioFringe_factor_slotRho (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) {r0 : Fin G.primaryCount}
    (hc : G.clockExpression 0 = .primary r0) (w : ComplexSpace n) :
    additiveGeomFactor hmodel X G (slotRho m) w =
      Complex.exp ((1 / (X.denominator : ℂ)) *
        (((Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0))) -
            Real.log (additiveOuterLeadCoeff hmodel G) : ℝ) : ℂ) +
          (additiveChartExtension G).background w (primaryLead (G.primary r0)) -
          (additiveChartExtension G).background w (additiveOuterLeadNode hmodel G))) := by
  unfold additiveGeomFactor
  simp only [slotRho, additiveGeomScalarFactor, hc]
  simp

private theorem ratioFringe_smallArgs0_primary (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) {r0 : Fin G.primaryCount}
    (hc : G.clockExpression 0 = .primary r0)
    (y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n) :
    additiveSmallArgs hmodel X G y 0 =
      y.1 (slotRho m) * unitPower (1 / (X.denominator : ℝ)) (additiveThetaInner G y) *
        unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G y) := by
  unfold additiveSmallArgs
  simp only [hc]
  rfl

private theorem ratioFringe_smallArgs0_ordinary (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hc : G.clockExpression 0 = .ordinary v)
    (y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n) :
    additiveSmallArgs hmodel X G y 0 =
      chargePower X.denominator 1 (chartClock0Ord G y.2) * y.1 (slotHQ m) *
        unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G y) := by
  unfold additiveSmallArgs
  simp only [hc]
  rfl

private theorem ratioFringe_unitPower_pow_pos (d : ℕ) (α : ℝ) (hα : (d : ℝ) * α = 1) (θ : ℂ)
    (hθ : 1 + θ ≠ 0) : unitPower α θ ^ d = 1 + θ := by
  unfold unitPower
  rw [← Complex.exp_nat_mul]
  have hL : (d : ℂ) * ((α : ℂ) * Complex.log (1 + θ)) =
      (((d : ℝ) * α : ℝ) : ℂ) * Complex.log (1 + θ) := by push_cast; ring
  rw [hL, hα]
  simp [Complex.exp_log hθ]

private theorem ratioFringe_unitPower_pow_neg (d : ℕ) (α : ℝ) (hα : (d : ℝ) * α = -1) (θ : ℂ)
    (hθ : 1 + θ ≠ 0) : unitPower α θ ^ d = (1 + θ)⁻¹ := by
  unfold unitPower
  rw [← Complex.exp_nat_mul]
  have hL : (d : ℂ) * ((α : ℂ) * Complex.log (1 + θ)) =
      (((d : ℝ) * α : ℝ) : ℂ) * Complex.log (1 + θ) := by push_cast; ring
  rw [hL, hα]
  rw [show ((-1 : ℝ) : ℂ) * Complex.log (1 + θ) = -Complex.log (1 + θ) by push_cast; ring]
  rw [Complex.exp_neg, Complex.exp_log hθ]

private theorem ratioFringe_flagFirstIndex_of_vanish {m : ℕ} (ν : Space m) (j : ℕ) (hj : j ≤ m)
    (h : ∀ l : Fin m, l.val < j → ν l = 0) : j ≤ flagFirstIndex ν := by
  classical
  unfold flagFirstIndex
  split_ifs with hex
  · by_contra hlt
    push_neg at hlt
    obtain ⟨hl, hne⟩ := Nat.find_spec hex
    exact hne (h ⟨Nat.find hex, hl⟩ hlt)
  · exact hj

private theorem ratioFringe_vanish_of_flagFirstIndex {m : ℕ} (ν : Space m) (j : ℕ)
    (h : j ≤ flagFirstIndex ν) (l : Fin m) (hl : l.val < j) : ν l = 0 := by
  classical
  by_contra hne
  have hex : ∃ l' : ℕ, ∃ hl' : l' < m, ν ⟨l', hl'⟩ ≠ 0 := ⟨l.val, l.isLt, hne⟩
  unfold flagFirstIndex at h
  rw [dif_pos hex] at h
  have hmin : Nat.find hex ≤ l.val := Nat.find_min' hex ⟨l.isLt, hne⟩
  omega

private theorem ratioFringe_chargePower_pow (d : ℕ) (hd : d ≠ 0) (z : ℂ) :
    chargePower d 1 z ^ d = z := by
  unfold chargePower
  rw [← Complex.cpow_nat_mul]
  have hdd : (d : ℂ) * (((1 : ℤ) : ℂ) / (d : ℂ)) = 1 := by
    push_cast
    field_simp
  rw [hdd, Complex.cpow_one]

private theorem ratioFringe_scaled_sum {m : ℕ} (d : ℕ) (hd : (d : ℂ) ≠ 0) (c : Fin m → ℝ) (Z : Fin m → ℂ) :
    (d : ℂ) * ∑ v, (((1 / (d : ℝ)) • c) v : ℂ) * Z v = ∑ v, (c v : ℂ) * Z v := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp

private theorem ratioFringe_argument_slotRho_pow_primary (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) {r0 : Fin G.primaryCount}
    (hc : G.clockExpression 0 = .primary r0) (x : ComplexSpace (n + k)) :
    (additiveGeomPresentation hmodel X G).argument (slotRho m) x ^ X.denominator *
        Complex.exp (outerLeadLog hmodel G x) =
      Complex.exp (innerLeadLog G r0 x) := by
  have hd : (X.denominator : ℂ) ≠ 0 := by exact_mod_cast X.denominator_pos.ne'
  rw [ratioFringe_argument_eq, ratioFringe_exponent_slotRho hmodel X G hc, ratioFringe_factor_slotRho hmodel X G hc]
  rw [← Complex.exp_add, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  have hS := ratioFringe_scaled_sum (m := m) X.denominator hd
    (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0))) (fun v => flagScales (additiveChartExtension G) x v)
  have hB : (X.denominator : ℂ) * ((1 / (X.denominator : ℂ)) *
      (((Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0))) -
          Real.log (additiveOuterLeadCoeff hmodel G) : ℝ) : ℂ) +
        (additiveChartExtension G).background (complexOrdinaryPart x) (primaryLead (G.primary r0)) -
        (additiveChartExtension G).background (complexOrdinaryPart x) (additiveOuterLeadNode hmodel G)))
      = (((Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0))) -
          Real.log (additiveOuterLeadCoeff hmodel G) : ℝ) : ℂ) +
        (additiveChartExtension G).background (complexOrdinaryPart x) (primaryLead (G.primary r0)) -
        (additiveChartExtension G).background (complexOrdinaryPart x) (additiveOuterLeadNode hmodel G)) := by
    field_simp
  unfold outerLeadLog innerLeadLog nodeScaleLog
  simp only [Pi.sub_apply, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib] at hS hB ⊢
  linear_combination (-1 : ℂ) * hS + hB

private theorem ratioFringe_argument_slotHQ_pow_ordinary (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k)) :
    (additiveGeomPresentation hmodel X G).argument (slotHQ m) x ^ X.denominator *
        Complex.exp (outerLeadLog hmodel G x) = 1 := by
  have hd : (X.denominator : ℂ) ≠ 0 := by exact_mod_cast X.denominator_pos.ne'
  have hexp : additiveGeomExponent hmodel X G (slotHQ m) = (1 / (X.denominator : ℝ)) • F.coefficient (additiveOuterLeadNode hmodel G) := by
    unfold additiveGeomExponent
    simp [slotHQ, additiveGeomScalarExp]
  have hfac : ∀ w, additiveGeomFactor hmodel X G (slotHQ m) w = Complex.exp (-(1 / (X.denominator : ℂ)) * ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) + (additiveChartExtension G).background w (additiveOuterLeadNode hmodel G))) := by
    intro w
    unfold additiveGeomFactor
    simp [slotHQ, additiveGeomScalarFactor]
  rw [ratioFringe_argument_eq, hexp, hfac]
  rw [← Complex.exp_add, ← Complex.exp_nat_mul, ← Complex.exp_add]
  conv_rhs => rw [← Complex.exp_zero]
  congr 1
  have hS := ratioFringe_scaled_sum (m := m) X.denominator hd (F.coefficient (additiveOuterLeadNode hmodel G))
    (fun v => flagScales (additiveChartExtension G) x v)
  have hB : (X.denominator : ℂ) * (-(1 / (X.denominator : ℂ)) *
      ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) + (additiveChartExtension G).background (complexOrdinaryPart x) (additiveOuterLeadNode hmodel G)))
      = -((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) + (additiveChartExtension G).background (complexOrdinaryPart x) (additiveOuterLeadNode hmodel G)) := by
    field_simp
  unfold outerLeadLog nodeScaleLog
  linear_combination (-1 : ℂ) * hS + hB

private theorem ratioFringe_exp_le (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le, Real.exp_pos x]

private theorem ratioFringe_ratio_arith {zd Lx Rx R0 N N0 L0 z0d q0 qx bA : ℝ}
    (hLx : 0 < Lx) (hR0 : 0 < R0) (hzd : 0 ≤ zd) (hN0N : 0 ≤ N)
    (hid1 : zd * Lx = Rx * N) (hid0 : z0d * L0 = R0 * N0)
    (hprem : z0d * L0 < 16 * q0)
    (hN : N ≤ 35 / 29) (hN0 : 15 / 17 ≤ N0) (hR : Rx ≤ Real.exp (1 / 8) * R0)
    (hbin : bA ≤ Real.exp (5 / 32) * Lx) (hq0 : 1 ≤ q0) (hqx : q0 - 1 / 8 ≤ qx) :
    zd * bA < 64 * qx := by
  have hexp : Real.exp (5 / 32) * Real.exp (1 / 8) ≤ 32 / 23 := by
    rw [← Real.exp_add]
    calc Real.exp (5 / 32 + 1 / 8) ≤ 1 / (1 - (5 / 32 + 1 / 8)) := ratioFringe_exp_le _ (by norm_num)
      _ = 32 / 23 := by norm_num
  have hE5 : 0 < Real.exp (5 / 32) := Real.exp_pos _
  have hE1 : 0 < Real.exp (1 / 8) := Real.exp_pos _
  have key1 : zd * bA ≤ Real.exp (5 / 32) * (Rx * N) := by
    calc zd * bA ≤ zd * (Real.exp (5 / 32) * Lx) := mul_le_mul_of_nonneg_left hbin hzd
      _ = Real.exp (5 / 32) * (zd * Lx) := by ring
      _ = Real.exp (5 / 32) * (Rx * N) := by rw [hid1]
  have hRN : Rx * N ≤ Real.exp (1 / 8) * R0 * (35 / 29) := by
    calc Rx * N ≤ (Real.exp (1 / 8) * R0) * N := mul_le_mul_of_nonneg_right hR hN0N
      _ ≤ (Real.exp (1 / 8) * R0) * (35 / 29) := mul_le_mul_of_nonneg_left hN (by positivity)
      _ = Real.exp (1 / 8) * R0 * (35 / 29) := rfl
  have hR0' : R0 < 272 / 15 * q0 := by
    have h1 : R0 * (15 / 17) ≤ R0 * N0 := mul_le_mul_of_nonneg_left hN0 hR0.le
    have h2 : R0 * N0 < 16 * q0 := by rw [← hid0]; exact hprem
    nlinarith
  have hq0pos : 0 < q0 := by linarith
  have key2 : zd * bA ≤ 32 / 23 * (35 / 29) * R0 := by
    calc zd * bA ≤ Real.exp (5 / 32) * (Rx * N) := key1
      _ ≤ Real.exp (5 / 32) * (Real.exp (1 / 8) * R0 * (35 / 29)) :=
          mul_le_mul_of_nonneg_left hRN hE5.le
      _ = (Real.exp (5 / 32) * Real.exp (1 / 8)) * (35 / 29) * R0 := by ring
      _ ≤ (32 / 23) * (35 / 29) * R0 := by
          apply mul_le_mul_of_nonneg_right _ hR0.le
          exact mul_le_mul_of_nonneg_right hexp (by norm_num)
      _ = 32 / 23 * (35 / 29) * R0 := rfl
  have key3 : 32 / 23 * (35 / 29) * R0 ≤ 32 / 23 * (35 / 29) * (272 / 15 * q0) :=
    mul_le_mul_of_nonneg_left hR0'.le (by norm_num)
  nlinarith

private theorem ratioFringe_identity_primary (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) {r0 : Fin G.primaryCount}
    (hc : G.clockExpression 0 = .primary r0) (x : ComplexSpace (n + k))
    (y1 : Fin (5 + 6 * m) → ℂ)
    (hy1 : y1 (slotRho m) = (additiveGeomPresentation hmodel X G).argument (slotRho m) x)
    (hq : ‖additiveThetaInner G (y1, complexOrdinaryPart x)‖ < 1)
    (hQ : ‖additiveThetaQ hmodel G (y1, complexOrdinaryPart x)‖ < 1) :
    ‖additiveSmallArgs hmodel X G (y1, complexOrdinaryPart x) 0‖ ^ X.denominator *
        Real.exp (outerLeadLog hmodel G x).re =
      Real.exp (innerLeadLog G r0 x).re *
        (‖1 + additiveThetaInner G (y1, complexOrdinaryPart x)‖ *
          ‖1 + additiveThetaQ hmodel G (y1, complexOrdinaryPart x)‖⁻¹) := by
  have hne : ∀ θ : ℂ, ‖θ‖ < 1 → 1 + θ ≠ 0 := by
    intro θ hθ h
    have h' : θ = -1 := by linear_combination h
    rw [h', norm_neg, norm_one] at hθ
    exact lt_irrefl _ hθ
  have hd : (X.denominator : ℝ) ≠ 0 := by exact_mod_cast X.denominator_pos.ne'
  have hα1 : (X.denominator : ℝ) * (1 / (X.denominator : ℝ)) = 1 := by field_simp
  have hα2 : (X.denominator : ℝ) * (-1 / (X.denominator : ℝ)) = -1 := by field_simp
  have hy1' : (y1, complexOrdinaryPart x).1 (slotRho m) =
      (additiveGeomPresentation hmodel X G).argument (slotRho m) x := hy1
  have hz : additiveSmallArgs hmodel X G (y1, complexOrdinaryPart x) 0 ^ X.denominator *
      Complex.exp (outerLeadLog hmodel G x) =
      (Complex.exp (innerLeadLog G r0 x)) *
        ((1 + additiveThetaInner G (y1, complexOrdinaryPart x)) *
          (1 + additiveThetaQ hmodel G (y1, complexOrdinaryPart x))⁻¹) := by
    rw [ratioFringe_smallArgs0_primary hmodel X G hc, mul_pow, mul_pow,
      ratioFringe_unitPower_pow_pos X.denominator _ hα1 _ (hne _ hq),
      ratioFringe_unitPower_pow_neg X.denominator _ hα2 _ (hne _ hQ), hy1']
    rw [← ratioFringe_argument_slotRho_pow_primary hmodel X G hc x]
    ring
  have key : ‖additiveSmallArgs hmodel X G (y1, complexOrdinaryPart x) 0‖ ^ X.denominator *
      Real.exp (outerLeadLog hmodel G x).re =
      ‖additiveSmallArgs hmodel X G (y1, complexOrdinaryPart x) 0 ^ X.denominator *
        Complex.exp (outerLeadLog hmodel G x)‖ := by
    rw [norm_mul, norm_pow, Complex.norm_exp]
  rw [key, hz, norm_mul, Complex.norm_exp, norm_mul, norm_inv]

private theorem ratioFringe_identity_ordinary (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hc : G.clockExpression 0 = .ordinary v) (x : ComplexSpace (n + k))
    (y1 : Fin (5 + 6 * m) → ℂ)
    (hy1 : y1 (slotHQ m) = (additiveGeomPresentation hmodel X G).argument (slotHQ m) x)
    (hQ : ‖additiveThetaQ hmodel G (y1, complexOrdinaryPart x)‖ < 1) :
    ‖additiveSmallArgs hmodel X G (y1, complexOrdinaryPart x) 0‖ ^ X.denominator *
        Real.exp (outerLeadLog hmodel G x).re =
      ‖chartClock0Ord G (complexOrdinaryPart x)‖ *
        ‖1 + additiveThetaQ hmodel G (y1, complexOrdinaryPart x)‖⁻¹ := by
  have hne : ∀ θ : ℂ, ‖θ‖ < 1 → 1 + θ ≠ 0 := by
    intro θ hθ h
    have h' : θ = -1 := by linear_combination h
    rw [h', norm_neg, norm_one] at hθ
    exact lt_irrefl _ hθ
  have hd : (X.denominator : ℝ) ≠ 0 := by exact_mod_cast X.denominator_pos.ne'
  have hα2 : (X.denominator : ℝ) * (-1 / (X.denominator : ℝ)) = -1 := by field_simp
  have hdN : X.denominator ≠ 0 := X.denominator_pos.ne'
  have hy1' : (y1, complexOrdinaryPart x).1 (slotHQ m) =
      (additiveGeomPresentation hmodel X G).argument (slotHQ m) x := hy1
  have hz : additiveSmallArgs hmodel X G (y1, complexOrdinaryPart x) 0 ^ X.denominator *
      Complex.exp (outerLeadLog hmodel G x) =
      chartClock0Ord G (complexOrdinaryPart x) *
        ((additiveGeomPresentation hmodel X G).argument (slotHQ m) x ^ X.denominator *
          Complex.exp (outerLeadLog hmodel G x)) *
        (1 + additiveThetaQ hmodel G (y1, complexOrdinaryPart x))⁻¹ := by
    rw [ratioFringe_smallArgs0_ordinary hmodel X G hc, mul_pow, mul_pow, ratioFringe_chargePower_pow _ hdN,
      ratioFringe_unitPower_pow_neg X.denominator _ hα2 _ (hne _ hQ), hy1']
    ring
  have hfin := ratioFringe_argument_slotHQ_pow_ordinary hmodel X G x
  have key : ‖additiveSmallArgs hmodel X G (y1, complexOrdinaryPart x) 0‖ ^ X.denominator *
      Real.exp (outerLeadLog hmodel G x).re =
      ‖additiveSmallArgs hmodel X G (y1, complexOrdinaryPart x) 0 ^ X.denominator *
        Complex.exp (outerLeadLog hmodel G x)‖ := by
    rw [norm_mul, norm_pow, Complex.norm_exp]
  rw [key, hz, hfin, mul_one, norm_mul, norm_inv]

private theorem ratioFringe_one_add_bounds (θ : ℂ) : 1 - ‖θ‖ ≤ ‖1 + θ‖ ∧ ‖1 + θ‖ ≤ 1 + ‖θ‖ := by
  constructor
  · have h := norm_sub_le (1 + θ) θ
    simp only [add_sub_cancel_right, norm_one] at h
    linarith
  · have h := norm_add_le (1 : ℂ) θ
    simpa using h

private theorem ratioFringe_ratio_ord {zd Lx N bA qx : ℝ} (hzd : 0 ≤ zd) (hLx : 0 < Lx) (hN0 : 0 ≤ N)
    (hid : zd * Lx = qx * N) (hN : N ≤ 32 / 29) (hbin : bA ≤ Real.exp (5 / 32) * Lx)
    (hqx : 0 < qx) : zd * bA < 64 * qx := by
  have hE : Real.exp (5 / 32) ≤ 32 / 27 := by
    calc Real.exp (5 / 32) ≤ 1 / (1 - 5 / 32) := ratioFringe_exp_le _ (by norm_num)
      _ = 32 / 27 := by norm_num
  have h1 : zd * bA ≤ Real.exp (5 / 32) * (qx * N) := by
    calc zd * bA ≤ zd * (Real.exp (5 / 32) * Lx) := mul_le_mul_of_nonneg_left hbin hzd
      _ = Real.exp (5 / 32) * (zd * Lx) := by ring
      _ = Real.exp (5 / 32) * (qx * N) := by rw [hid]
  have h2 : Real.exp (5 / 32) * (qx * N) ≤ 32 / 27 * (qx * (32 / 29)) := by
    apply mul_le_mul hE (mul_le_mul_of_nonneg_left hN hqx.le) (by positivity) (by norm_num)
  nlinarith

private theorem ratioFringe_retained_lead {m : ℕ} (j : ℕ) (hj : j ≤ m) (ν μ : Space m)
    (hν : j ≤ flagFirstIndex ν) (hμ : j ≤ flagFirstIndex (ν - μ)) :
    j ≤ flagFirstIndex μ := by
  apply ratioFringe_flagFirstIndex_of_vanish μ j hj
  intro v hv
  have h1 := ratioFringe_vanish_of_flagFirstIndex ν j hν v hv
  have h2 := ratioFringe_vanish_of_flagFirstIndex (ν - μ) j hμ v hv
  simp only [Pi.sub_apply] at h2
  linarith

private theorem ratioFringe_slotRho_retained (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) {r0 : Fin G.primaryCount}
    (hc : G.clockExpression 0 = .primary r0) (j : ℕ) (hj : j ≤ m)
    (hjr : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0)))) :
    j ≤ flagFirstIndex (additiveGeomExponent hmodel X G (slotRho m)) := by
  rw [ratioFringe_exponent_slotRho hmodel X G hc]
  apply ratioFringe_flagFirstIndex_of_vanish _ j hj
  intro v hv
  have h2 := ratioFringe_vanish_of_flagFirstIndex _ j hjr v hv
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h2 ⊢
  rw [h2, mul_zero]

private theorem ratioFringe_slotHQ_retained (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (j : ℕ) (hj : j ≤ m)
    (hjs : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) :
    j ≤ flagFirstIndex (additiveGeomExponent hmodel X G (slotHQ m)) := by
  have hexp : additiveGeomExponent hmodel X G (slotHQ m) = (1 / (X.denominator : ℝ)) • F.coefficient (additiveOuterLeadNode hmodel G) := by
    unfold additiveGeomExponent
    simp [slotHQ, additiveGeomScalarExp]
  rw [hexp]
  apply ratioFringe_flagFirstIndex_of_vanish _ j hj
  intro v hv
  have h1 := ratioFringe_vanish_of_flagFirstIndex _ j hjs v hv
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [h1, mul_zero]

private theorem ratioFringe_innerLog_motion (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r0 : Fin G.primaryCount) (j : ℕ)
    (hl : j ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r0)))) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x₀ x : ComplexSpace (n + k),
      complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      |(innerLeadLog G r0 x).re - (innerLeadLog G r0 x₀).re| ≤
        L * (‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ +
          ∑ l : Fin m, if j ≤ l.val then
            ‖flagScales (additiveChartExtension G) x l -
              flagScales (additiveChartExtension G) x₀ l‖ else 0) := by
  obtain ⟨L, hL0, hL⟩ := nodeScaleLog_lipschitz_retained X G j (primaryLead (G.primary r0)) hl
  refine ⟨L, hL0, fun x₀ x h₀ hx => ?_⟩
  have hdiff : innerLeadLog G r0 x - innerLeadLog G r0 x₀ =
      nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0)) x -
        nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0)) x₀ := by
    unfold innerLeadLog; ring
  have hre : |(innerLeadLog G r0 x).re - (innerLeadLog G r0 x₀).re| ≤
      ‖innerLeadLog G r0 x - innerLeadLog G r0 x₀‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (innerLeadLog G r0 x - innerLeadLog G r0 x₀)
  rw [hdiff] at hre
  exact hre.trans (hL x₀ x h₀ hx)

private theorem ratioFringe_comb_le {m : ℕ} (j : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (a : ℝ) (ha : a ≤ δ)
    (f : Fin m → ℝ) (hf : ∀ l : Fin m, j ≤ l.val → f l ≤ δ) (hf0 : ∀ l, 0 ≤ f l) :
    a + ∑ l : Fin m, (if j ≤ l.val then f l else 0) ≤ ((m : ℝ) + 1) * δ := by
  have hsum : ∑ l : Fin m, (if j ≤ l.val then f l else 0) ≤ ∑ _l : Fin m, δ := by
    apply Finset.sum_le_sum
    intro l _
    split_ifs with hl
    · exact hf l hl
    · exact hδ
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  nlinarith


private theorem ratioFringe_inv_bounds {w : ℂ} {lo hi : ℝ} (hlo : 0 < lo) (h1 : lo ≤ ‖w‖) (h2 : ‖w‖ ≤ hi) :
    1 / hi ≤ ‖w‖⁻¹ ∧ ‖w‖⁻¹ ≤ 1 / lo := by
  have hw : 0 < ‖w‖ := lt_of_lt_of_le hlo h1
  simp only [inv_eq_one_div]
  exact ⟨one_div_le_one_div_of_le hw h2, one_div_le_one_div_of_le hlo h1⟩

private theorem ratioFringe_bin {L0 Lx : ℝ} {p : ℤ} (hwin : |16 * Lx - 16 * L0| < 1 / 2)
    (hp : p ∈ Finset.Icc (⌊16 * L0⌋ - 1) (⌊16 * L0⌋ + 2)) :
    binAnchor p ≤ Real.exp (5 / 32) * Real.exp Lx := by
  have hp2 : (p : ℝ) ≤ 16 * L0 + 2 := by
    have h := (Finset.mem_Icc.mp hp).2
    have h' : (p : ℝ) ≤ ((⌊16 * L0⌋ + 2 : ℤ) : ℝ) := by exact_mod_cast h
    have hf := Int.floor_le (16 * L0)
    push_cast at h'
    linarith
  have hw := abs_lt.mp hwin
  unfold binAnchor
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [hw.1, hw.2]

private theorem ratioFringe_pointAt_fst {E : FlagChartExtension D} (P : FlagPresentation E)
    (j : ℕ) (x : ComplexSpace (n + k)) (t : Fin P.count) (hnot : ¬ P.Early j t) :
    (P.pointAt j x).1 t = P.argument t x := by
  unfold FlagPresentation.pointAt
  simp [hnot]

private theorem ratioFringe_pointAt_add {E : FlagChartExtension D} (P : FlagPresentation E)
    (j : ℕ) (x : ComplexSpace (n + k)) (v : Fin P.count → ℂ) (t : Fin P.count)
    (hnot : ¬ P.Early j t) (hv : ∀ u, ¬ P.Early j u → v u = 0) :
    ((P.pointAt j x).1 + v) t = P.argument t x := by
  rw [Pi.add_apply, ratioFringe_pointAt_fst P j x t hnot, hv t hnot, add_zero]

set_option maxHeartbeats 800000 in
private theorem ratioFringe_primary_branch (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) {r0 : Fin G.primaryCount}
    (hc : G.clockExpression 0 = .primary r0) (j : ℕ) (hj : j ≤ m)
    (hjr : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0))))
    (x₀ x : ComplexSpace (n + k))
    (hx₀ : x₀ ∈ (additiveGeomPresentation hmodel X G).extractDomain j)
    (hratio₀ : additiveRatioMargin hmodel X G j x₀)
    (v : Fin (5 + 6 * m) → ℂ)
    (hv : ∀ u, ¬ (additiveGeomPresentation hmodel X G).Early j u → v u = 0)
    (hmid : (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v,
      complexOrdinaryPart x) ∈ additiveGeomMidRoom hmodel X G)
    (p : ℤ) (hbin : binAnchor p ≤ Real.exp (5 / 32) * Real.exp (outerLeadLog hmodel G x).re)
    (hRdiff : |(innerLeadLog G r0 x).re - (innerLeadLog G r0 x₀).re| ≤ 1 / 8)
    (hq0 : 1 ≤ ‖chartClock0Val G x₀‖) (hqx : ‖chartClock0Val G x₀‖ - 1 / 8 ≤ ‖chartClock0Val G x‖) :
    ‖additiveSmallArgs hmodel X G
        (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v,
          complexOrdinaryPart x) 0‖ ^ X.denominator * binAnchor p <
      64 * ‖chartClock0Val G x‖ := by
  have hnot : ¬ (additiveGeomPresentation hmodel X G).Early j (slotRho m) := by
    unfold FlagPresentation.Early
    exact not_lt.mpr (ratioFringe_slotRho_retained hmodel X G hc j hj hjr)
  have hθq : ‖additiveThetaInner G
      (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v, complexOrdinaryPart x)‖ ≤ 3 / 32 :=
    hmid.2.2.1
  have hθQ : ‖additiveThetaQ hmodel G
      (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v, complexOrdinaryPart x)‖ ≤ 3 / 32 :=
    hmid.2.1
  have hy1 : (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v) (slotRho m) =
      (additiveGeomPresentation hmodel X G).argument (slotRho m) x :=
    ratioFringe_pointAt_add (additiveGeomPresentation hmodel X G) j x v (slotRho m) hnot hv
  have hid := ratioFringe_identity_primary hmodel X G hc x
    (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v) hy1 (by linarith) (by linarith)
  have hy₀1 : ((additiveGeomPresentation hmodel X G).pointAt j x₀).1 (slotRho m) =
      (additiveGeomPresentation hmodel X G).argument (slotRho m) x₀ :=
    ratioFringe_pointAt_fst (additiveGeomPresentation hmodel X G) j x₀ (slotRho m) hnot
  have hroom₀ := hx₀.2
  obtain ⟨-, hθQ0', hθq0', -⟩ := hroom₀
  have hθq0 : ‖additiveThetaInner G
      (((additiveGeomPresentation hmodel X G).pointAt j x₀).1, complexOrdinaryPart x₀)‖ < 1 / 16 :=
    hθq0'
  have hθQ0 : ‖additiveThetaQ hmodel G
      (((additiveGeomPresentation hmodel X G).pointAt j x₀).1, complexOrdinaryPart x₀)‖ < 1 / 16 :=
    hθQ0'
  have hid0 := ratioFringe_identity_primary hmodel X G hc x₀
    ((additiveGeomPresentation hmodel X G).pointAt j x₀).1 hy₀1 (by linarith) (by linarith)
  have hprem : ‖additiveSmallArgs hmodel X G
      (((additiveGeomPresentation hmodel X G).pointAt j x₀).1, complexOrdinaryPart x₀) 0‖ ^
        X.denominator * Real.exp (outerLeadLog hmodel G x₀).re <
      16 * ‖chartClock0Val G x₀‖ := hratio₀
  have hθq_y := hθq
  have hθQ_y := hθQ
  obtain ⟨hqlo, hqhi⟩ := ratioFringe_one_add_bounds (additiveThetaInner G
      (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v, complexOrdinaryPart x))
  obtain ⟨hQlo, hQhi⟩ := ratioFringe_one_add_bounds (additiveThetaQ hmodel G
      (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v, complexOrdinaryPart x))
  obtain ⟨hql0, hqh0⟩ := ratioFringe_one_add_bounds (additiveThetaInner G
      (((additiveGeomPresentation hmodel X G).pointAt j x₀).1, complexOrdinaryPart x₀))
  obtain ⟨hQl0, hQh0⟩ := ratioFringe_one_add_bounds (additiveThetaQ hmodel G
      (((additiveGeomPresentation hmodel X G).pointAt j x₀).1, complexOrdinaryPart x₀))
  have hN : ‖1 + additiveThetaInner G
      (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v, complexOrdinaryPart x)‖ *
      ‖1 + additiveThetaQ hmodel G
      (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v, complexOrdinaryPart x)‖⁻¹ ≤
        35 / 29 := by
    have hA : ‖1 + additiveThetaInner G
        (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v, complexOrdinaryPart x)‖ ≤
          35 / 32 := by linarith
    have hB' : ‖1 + additiveThetaQ hmodel G
        (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v, complexOrdinaryPart x)‖⁻¹ ≤
          1 / (29 / 32) := by
      have := (ratioFringe_inv_bounds (w := 1 + additiveThetaQ hmodel G
        (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v, complexOrdinaryPart x))
        (lo := 29 / 32) (hi := 1 + 3 / 32) (by norm_num) (by linarith) (by linarith)).2
      exact this
    calc _ ≤ (35 / 32) * (1 / (29 / 32)) :=
          mul_le_mul hA hB' (inv_nonneg.mpr (norm_nonneg _)) (by norm_num)
      _ = 35 / 29 := by norm_num
  have hN0 : 15 / 17 ≤ ‖1 + additiveThetaInner G
      (((additiveGeomPresentation hmodel X G).pointAt j x₀).1, complexOrdinaryPart x₀)‖ *
      ‖1 + additiveThetaQ hmodel G
      (((additiveGeomPresentation hmodel X G).pointAt j x₀).1, complexOrdinaryPart x₀)‖⁻¹ := by
    have hA : 15 / 16 ≤ ‖1 + additiveThetaInner G
        (((additiveGeomPresentation hmodel X G).pointAt j x₀).1, complexOrdinaryPart x₀)‖ := by
      linarith
    have hB : 16 / 17 ≤ ‖1 + additiveThetaQ hmodel G
        (((additiveGeomPresentation hmodel X G).pointAt j x₀).1, complexOrdinaryPart x₀)‖⁻¹ := by
      have := (ratioFringe_inv_bounds (w := 1 + additiveThetaQ hmodel G
        (((additiveGeomPresentation hmodel X G).pointAt j x₀).1, complexOrdinaryPart x₀))
        (lo := 15 / 16) (hi := 17 / 16) (by norm_num) (by linarith) (by linarith)).1
      have h2 : (1 / (17 / 16) : ℝ) = 16 / 17 := by norm_num
      linarith
    calc (15 / 17 : ℝ) = (15 / 16) * (16 / 17) := by norm_num
      _ ≤ _ := mul_le_mul hA hB (by norm_num) (norm_nonneg _)
  have hR : Real.exp (innerLeadLog G r0 x).re ≤
      Real.exp (1 / 8) * Real.exp (innerLeadLog G r0 x₀).re := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := (abs_le.mp hRdiff).2
    linarith
  exact ratioFringe_ratio_arith (Real.exp_pos _) (Real.exp_pos _) (pow_nonneg (norm_nonneg _) _)
    (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _))) hid hid0 hprem hN hN0 hR hbin
    hq0 hqx

set_option maxHeartbeats 800000 in
private theorem ratioFringe_ordinary_branch (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) {v0 : BoundedOrdinaryInput D.ordinaryDomain}
    (hc : G.clockExpression 0 = .ordinary v0) (j : ℕ) (hj : j ≤ m)
    (hjs : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)))
    (x : ComplexSpace (n + k))
    (v : Fin (5 + 6 * m) → ℂ)
    (hv : ∀ u, ¬ (additiveGeomPresentation hmodel X G).Early j u → v u = 0)
    (hmid : (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v,
      complexOrdinaryPart x) ∈ additiveGeomMidRoom hmodel X G)
    (p : ℤ) (hbin : binAnchor p ≤ Real.exp (5 / 32) * Real.exp (outerLeadLog hmodel G x).re)
    (hqpos : 0 < ‖chartClock0Val G x‖) :
    ‖additiveSmallArgs hmodel X G
        (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v,
          complexOrdinaryPart x) 0‖ ^ X.denominator * binAnchor p <
      64 * ‖chartClock0Val G x‖ := by
  have hnot : ¬ (additiveGeomPresentation hmodel X G).Early j (slotHQ m) := by
    unfold FlagPresentation.Early
    exact not_lt.mpr (ratioFringe_slotHQ_retained hmodel X G j hj hjs)
  have hQ : ‖additiveThetaQ hmodel G
      (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v, complexOrdinaryPart x)‖ ≤ 3 / 32 :=
    hmid.2.1
  have hy1 : (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v) (slotHQ m) =
      (additiveGeomPresentation hmodel X G).argument (slotHQ m) x :=
    ratioFringe_pointAt_add (additiveGeomPresentation hmodel X G) j x v (slotHQ m) hnot hv
  have hid := ratioFringe_identity_ordinary hmodel X G hc x
    (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v) hy1 (by linarith)
  rw [← chartClock0Val_ordinary G hc x] at hid
  have hN : ‖1 + additiveThetaQ hmodel G
      (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v, complexOrdinaryPart x)‖⁻¹ ≤
        32 / 29 := by
    have hb := ratioFringe_one_add_bounds (additiveThetaQ hmodel G
      (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v, complexOrdinaryPart x))
    have := (ratioFringe_inv_bounds (w := 1 + additiveThetaQ hmodel G
      (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v, complexOrdinaryPart x))
      (lo := 29 / 32) (hi := 1 + 3 / 32) (by norm_num) (by linarith [hb.1]) (by linarith [hb.2])).2
    have h2 : (1 / (29 / 32) : ℝ) = 32 / 29 := by norm_num
    linarith
  exact ratioFringe_ratio_ord (pow_nonneg (norm_nonneg _) _) (Real.exp_pos _)
    (inv_nonneg.mpr (norm_nonneg _)) hid hN hbin hqpos

set_option maxHeartbeats 800000 in
private theorem ratioFringe_kernel (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (j : ℕ) (hj : j ≤ m)
    (hjs : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)))
    (hjr : ∀ r0, G.clockExpression 0 = .primary r0 →
      j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))))
    (x₀ x : ComplexSpace (n + k))
    (hx₀ : x₀ ∈ (additiveGeomPresentation hmodel X G).extractDomain j)
    (hratio₀ : additiveRatioMargin hmodel X G j x₀)
    (v : Fin (5 + 6 * m) → ℂ)
    (hv : ∀ u, ¬ (additiveGeomPresentation hmodel X G).Early j u → v u = 0)
    (hmid : (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v,
      complexOrdinaryPart x) ∈ additiveGeomMidRoom hmodel X G)
    (p : ℤ) (hbin : binAnchor p ≤ Real.exp (5 / 32) * Real.exp (outerLeadLog hmodel G x).re)
    (hRdiff : ∀ r0, G.clockExpression 0 = .primary r0 →
      |(innerLeadLog G r0 x).re - (innerLeadLog G r0 x₀).re| ≤ 1 / 8)
    (hq0 : 1 ≤ ‖chartClock0Val G x₀‖) (hqx : ‖chartClock0Val G x₀‖ - 1 / 8 ≤ ‖chartClock0Val G x‖)
    (hqpos : 0 < ‖chartClock0Val G x‖) :
    ‖additiveSmallArgs hmodel X G
        (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v,
          complexOrdinaryPart x) 0‖ ^ X.denominator * binAnchor p <
      64 * ‖chartClock0Val G x‖ := by
  rcases hc : G.clockExpression 0 with r0 | v0
  · exact ratioFringe_primary_branch hmodel X G hc j hj (hjr r0 hc) x₀ x hx₀ hratio₀ v hv hmid p hbin
      (hRdiff r0 hc) hq0 hqx
  · exact ratioFringe_ordinary_branch hmodel X G hc j hj hjs x v hv hmid p hbin hqpos


private theorem ratioFringe_innerLog_all (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (j : ℕ) (hj : j ≤ m)
    (hjs : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)))
    (hjr : ∀ r0, G.clockExpression 0 = .primary r0 →
      j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0)))) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ r0, G.clockExpression 0 = .primary r0 → ∀ x₀ x : ComplexSpace (n + k),
      complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      |(innerLeadLog G r0 x).re - (innerLeadLog G r0 x₀).re| ≤
        L * (‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ +
          ∑ l : Fin m, if j ≤ l.val then
            ‖flagScales (additiveChartExtension G) x l -
              flagScales (additiveChartExtension G) x₀ l‖ else 0) := by
  by_cases hex : ∃ r0, G.clockExpression 0 = .primary r0
  · obtain ⟨r1, hr1⟩ := hex
    obtain ⟨L, hL0, hL⟩ := ratioFringe_innerLog_motion X G r1 j
      (ratioFringe_retained_lead j hj _ _ hjs (hjr r1 hr1))
    refine ⟨L, hL0, fun r0 hr0 x₀ x h₀ hx => ?_⟩
    have hEq : r0 = r1 := by
      have h := hr0.symm.trans hr1
      injection h
    subst hEq
    exact hL x₀ x h₀ hx
  · exact ⟨0, le_refl _, fun r0 hr0 => absurd ⟨r0, hr0⟩ hex⟩


/- Proof outline. Write `P` for the geometric presentation of the additive flag map, `q₀` for the
inner clock at the base point and `ζ₀` for the ratio arguments. The anchor polydisc bounds the
ordinary point, the scales and the outer lead log on a ball of radius `ρ e^{-ct}`; a second
polydisc at a small step `δ` bounds the motion of the retained scales and of the ordinary point.
For a kernel point `y` on the ball, the ratio `‖ζ₀(y)‖^d e^{Re L}` equals `e^{Re L_inner}` times
unit factors when the inner clock is primary, and `‖q‖` times a unit factor when it is ordinary.
In the primary case the premise at the base point bounds `e^{Re L_inner}` by `16 ‖q₀‖` up to unit
factors, the inner log moves by at most `1/8` on the ball, the bin window gives
`binAnchor p ≤ e^{5/32} e^{Re L}`, and `‖q₀‖ ≥ 1` (inner room) keeps `‖q‖ ≥ 7‖q₀‖/8`; this gives
`‖ζ₀‖^d binAnchor p < 64 ‖q‖`. This ratio is the hypothesis of the fringe bounds at the kernel
points. Source: `06-additive.tex:1077–1078,1209–1300,1321–1335,1436–1450`; `07-regular.tex:528–557`. -/
set_option maxHeartbeats 800000 in
/-- Extraction of frozen outer fringe kernels on moving analytic balls.
The constants are uniform over all four active anchors and the kernel's
unit prefactor enters only through its uniform middle-room bound.
Source: `06-additive.tex:1209–1300,1436–1450`; `07-regular.tex:528–557`. -/
theorem additivePrefix_outerFringeExtract_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (hπ : π ∈ X.prefactors word sign n')
    (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hjs : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)))
    (hjr : ∀ r0, G.clockExpression 0 = .primary r0 →
      j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))))
    (U : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n → ℂ)
    (q : ℂ × ComplexSpace n → ℂ) (g : ComplexSpace (n + k) → ℂ)
    (M Lg ηq : ℝ) (hM : 0 ≤ M) (hLg : 0 ≤ Lg) (hηq : 0 < ηq)
    (hUan : ∀ y ∈ additiveGeomWideRoom hmodel X G, AnalyticAt ℂ U y)
    (hUbd : ∀ y ∈ additiveGeomMidRoom hmodel X G, ‖U y‖ ≤ M)
    (hqan : ∀ z w, w ∈ additiveGeomOrdDomain X G → AnalyticAt ℂ q (z, w))
    (hgan : ∀ x, complexOrdinaryPart x ∈ additiveGeomOrdDomain X G → AnalyticAt ℂ g x)
    (hgq : ∀ x, q (g x, complexOrdinaryPart x) = chartClock0Val G x)
    (hqmotion : ∀ x₀ x : ComplexSpace (n + k),
      complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      ‖q (g x, complexOrdinaryPart x) - q (g x₀, complexOrdinaryPart x₀)‖ ≤
        Lg * (‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ +
          ∑ l : Fin m, if j ≤ l.val then
            ‖flagScales (additiveChartExtension G) x l -
              flagScales (additiveChartExtension G) x₀ l‖ else 0)) :
    ∃ ρ c K C : ℝ, 0 < ρ ∧ 0 ≤ c ∧ 1 ≤ K ∧ 0 ≤ C ∧
      ∀ (t : ℝ), 0 ≤ t → ∀ x₀ : ComplexSpace (n + k),
        x₀ ∈ (additiveGeomPresentation hmodel X G).extractDomain j →
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
        (∀ l : Fin m, j ≤ l.val →
          ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j ≤ l.val →
          |(flagScales (additiveChartExtension G) x₀ l).re| ≤ t) →
        0 ≤ (outerLeadLog hmodel G x₀).re →
        ‖q (g x₀, complexOrdinaryPart x₀)‖ <
          (1 / 2) * Real.exp (outerLeadLog hmodel G x₀).re →
        Metric.closedBall (q (g x₀, complexOrdinaryPart x₀)) ηq ⊆
          additiveInnerRoom X.threshold X.angle sign →
        additiveRatioMargin hmodel X G j x₀ →
        ∀ p ∈ Finset.Icc (⌊16 * (outerLeadLog hmodel G x₀).re⌋ - 1)
            (⌊16 * (outerLeadLog hmodel G x₀).re⌋ + 2),
          AnalyticOnNhd ℂ (outerLeadLog hmodel G)
            (Metric.ball x₀ (ρ * Real.exp (-(c * t)))) ∧
          (∀ x ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t))),
            ‖outerLeadLog hmodel G x - outerLeadLog hmodel G x₀‖ ≤ 1 / 64) ∧
          AnalyticOnNhd ℂ
            (paramExtract (additiveGeomPresentation hmodel X G)
              (additivePrefix_outerFringeKernel hmodel X G word sign n' π U q p) g j hj α)
            (Metric.ball x₀ (ρ * Real.exp (-(c * t)))) ∧
          ∀ x ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t))),
            ‖paramExtract (additiveGeomPresentation hmodel X G)
              (additivePrefix_outerFringeKernel hmodel X G word sign n' π U q p) g j hj α x‖ ≤
                K * Real.exp (C * t) := by
  classical
  have hkernel_an : ∀ y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n),
      (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G →
      q y.2 ∈ additiveInnerRoom X.threshold X.angle sign →
      ∀ p : ℤ, ‖q y.2‖ < binAnchor p →
      ‖additiveSmallArgs hmodel X G (y.1, y.2.2) 0‖ ^ X.denominator * binAnchor p < 64 * ‖q y.2‖ →
        AnalyticAt ℂ (additivePrefix_outerFringeKernel hmodel X G word sign n' π U q p) y := by
    intro y hy qroom p hqanchor hrat
    have htarget := additiveGeomOrdDomain_subset_target X G hy.1
    have hargs := analyticAt_comp_of (analyticAt_proj1_22_local y)
      (analyticAt_additiveSmallArgs hmodel X G hy.1
        (lt_trans hy.2.1 (by norm_num)) (lt_trans hy.2.2.1 (by norm_num)))
    have hbnd : AnalyticAt ℂ
        (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => chartBoundedOrd G z.2.2) y :=
      analyticAt_comp_of (analyticAt_proj22_local y)
        (analyticAt_chartBoundedOrd G fun idx => Set.mem_iInter.mp htarget.1.1.2 idx)
    have hq_at : AnalyticAt ℂ
        (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => q z.2) y :=
      analyticAt_comp_of (analyticAt_snd (p := y)) (hqan _ _ hy.1)
    refine (analyticAt_comp_of (analyticAt_proj1_22_local y) (hUan _ hy)).mul
      (Finset.analyticAt_fun_sum _ fun r _ => ?_)
    have hf := X.fringe_analytic word sign n' π r (binAnchor p)
      (q y.2, additiveSmallArgs hmodel X G (y.1, y.2.2), chartBoundedOrd G y.2.2)
      ⟨qroom, hqanchor, hy.2.2.2, htarget.1.2, hrat⟩
    exact (analyticAt_comp_of (hq_at.prod (hargs.prod hbnd)) hf).mul
      ((analyticAt_invClockQ hmodel X G hy).pow r)
  let P := additiveGeomPresentation hmodel X G
  let inner : ComplexSpace (n + k) → ℂ := fun x => q (g x, complexOrdinaryPart x)
  obtain ⟨ρ₁, ε, Y, c₁, hρ₁, hε, hY, hc₁, hanchor⟩ :=
    additiveGeom_outerAnchorPolydisc hmodel X G j hjs sign inner Lg ηq hLg hηq hqmotion
  obtain ⟨L, hL0, hLin⟩ := ratioFringe_innerLog_all hmodel X G j hj hjs hjr
  let δ : ℝ := 1 / (8 * (L + Lg + 1) * ((m : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hkey : (8 * (L + Lg + 1) * ((m : ℝ) + 1)) * δ = 1 := by
    simp only [δ]
    field_simp
  have hA : 0 ≤ ((m : ℝ) + 1) * δ := by positivity
  have hLδ : L * (((m : ℝ) + 1) * δ) ≤ 1 / 8 := by
    nlinarith [mul_nonneg hL0 hA, mul_nonneg hLg hA]
  have hLgδ : Lg * (((m : ℝ) + 1) * δ) ≤ 1 / 8 := by
    nlinarith [mul_nonneg hL0 hA, mul_nonneg hLg hA]
  obtain ⟨ρ₂, ε₂, Y₂, c₂, hρ₂, hε₂, hY₂, hc₂, hloc⟩ :=
    additiveGeom_localPolydisc hmodel X G j δ hδ
  let ρ := min ρ₁ ρ₂
  let c := max c₁ c₂
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  have hc : 0 ≤ c := le_trans hc₁ (le_max_left _ _)
  have hsub : ∀ (x₀ : ComplexSpace (n + k)) (t : ℝ), 0 ≤ t →
      Metric.ball x₀ (ρ * Real.exp (-(c * t))) ⊆ Metric.ball x₀ (ρ₁ * Real.exp (-(c₁ * t))) ∧
      Metric.ball x₀ (ρ * Real.exp (-(c * t))) ⊆ Metric.ball x₀ (ρ₂ * Real.exp (-(c₂ * t))) := by
    intro x₀ t ht
    have h1 : c₁ * t ≤ c * t := mul_le_mul_of_nonneg_right (le_max_left _ _) ht
    have h2 : c₂ * t ≤ c * t := mul_le_mul_of_nonneg_right (le_max_right _ _) ht
    exact ⟨Metric.ball_subset_ball (mul_le_mul (min_le_left _ _)
        (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le hρ₁.le),
      Metric.ball_subset_ball (mul_le_mul (min_le_right _ _)
        (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le hρ₂.le)⟩
  let M₀ := M * (2 * (X.fringe_gevrey word sign n' π).choose)
  have hM₀ : 0 ≤ M₀ := mul_nonneg hM
    (mul_nonneg (by norm_num) (X.fringe_gevrey word sign n' π).choose_spec.1.le)
  obtain ⟨K, C, hK, hC, hextract⟩ :=
    paramExtract_localBall_bound P j hj α ρ ε M₀ Y c hρ hε hM₀ hY hc
  refine ⟨ρ, c, K, C, hρ, hc, hK, hC, ?_⟩
  intro t ht x₀ hx₀ hord hscales hre hL hq hmargin hratio p hp
  have hlocal := fun (x : ComplexSpace (n + k))
      (hx : x ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t)))) =>
    hanchor t ht x₀ hx₀ hord hscales hre hL hq hmargin x ((hsub x₀ t ht).1 hx)
  have hmot := fun (x : ComplexSpace (n + k))
      (hx : x ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t)))) =>
    hloc t ht x₀ hx₀ hord hscales hre x ((hsub x₀ t ht).2 hx)
  have hwide : ∀ y ∈ additiveGeomMidRoom hmodel X G, y ∈ additiveGeomWideRoom hmodel X G := by
    intro y hy
    refine ⟨Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) hy.1,
      lt_of_le_of_lt hy.2.1 (by norm_num), lt_of_le_of_lt hy.2.2.1 (by norm_num), ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hy.2.2.2 (by nlinarith [X.radius_positive])
  have hord₀wide : complexOrdinaryPart x₀ ∈
      Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) :=
    Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) hord
  have hq0 : 1 ≤ ‖chartClock0Val G x₀‖ := by
    have hin : q (g x₀, complexOrdinaryPart x₀) ∈ additiveInnerRoom X.threshold X.angle sign :=
      hmargin (Metric.mem_closedBall_self hηq.le)
    have h1 : X.threshold < (q (g x₀, complexOrdinaryPart x₀)).re := hin.1
    have h2 := Complex.re_le_norm (q (g x₀, complexOrdinaryPart x₀))
    rw [← hgq x₀]
    linarith [X.threshold_large]
  refine ⟨?_, fun x hx => (hlocal x hx).2.2.2.1, ?_⟩
  · intro x hx
    have hordx : complexOrdinaryPart x ∈ additiveGeomOrdDomain X G :=
      Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) (hlocal x hx).1
    exact analyticAt_const.add (analyticAt_nodeScaleLog (additiveChartExtension G) _
      (additiveGeomOrdDomain_subset_target X G hordx).1.1.1.1.1)
  apply hextract (additivePrefix_outerFringeKernel hmodel X G word sign n' π U q p) g t x₀ ht
  · intro x hx
    have hordx : complexOrdinaryPart x ∈ additiveGeomOrdDomain X G :=
      Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) (hlocal x hx).1
    exact ⟨hordx, hgan x hordx⟩
  · intro x hx v hearly hv
    obtain ⟨hordx, -, hwin, -, hqroom, hpanchors⟩ := hlocal x hx
    obtain ⟨hqanchor, hpoly⟩ := hpanchors p hp
    have hvc : ‖v‖ ≤ ε * Real.exp (-(c₁ * t)) :=
      hv.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left c₁ c₂) ht)))
        hε.le)
    obtain ⟨hmid, hinv⟩ := hpoly v hvc hearly
    have hy := hwide _ hmid
    have hordx_wide : complexOrdinaryPart x ∈
        Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) := hordx
    obtain ⟨-, hΔω, hΔflag, -⟩ := hmot x hx
    have hcomb : ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ +
        ∑ l : Fin m, (if j ≤ l.val then
          ‖flagScales (additiveChartExtension G) x l -
            flagScales (additiveChartExtension G) x₀ l‖ else 0) ≤ ((m : ℝ) + 1) * δ :=
      ratioFringe_comb_le j δ hδ.le _ hΔω
        (fun l => ‖flagScales (additiveChartExtension G) x l -
          flagScales (additiveChartExtension G) x₀ l‖) hΔflag (fun l => norm_nonneg _)
    have hqm := hqmotion x₀ x hord₀wide hordx_wide
    have hqdist : ‖q (g x, complexOrdinaryPart x) - q (g x₀, complexOrdinaryPart x₀)‖ ≤ 1 / 8 := by
      have h := mul_le_mul_of_nonneg_left hcomb hLg
      linarith [hLgδ]
    have hRdiff : ∀ r0, G.clockExpression 0 = .primary r0 →
        |(innerLeadLog G r0 x).re - (innerLeadLog G r0 x₀).re| ≤ 1 / 8 := fun r0 hr =>
      (hLin r0 hr x₀ x hord₀wide hordx_wide).trans
        ((mul_le_mul_of_nonneg_left hcomb hL0).trans hLδ)
    have hqx : ‖chartClock0Val G x₀‖ - 1 / 8 ≤ ‖chartClock0Val G x‖ := by
      have h1 := norm_sub_norm_le (q (g x₀, complexOrdinaryPart x₀))
        (q (g x, complexOrdinaryPart x))
      rw [norm_sub_rev] at h1
      rw [← hgq x₀, ← hgq x]
      linarith
    have hq0' : 1 ≤ ‖chartClock0Val G x₀‖ := hq0
    have hqpos : 0 < ‖chartClock0Val G x‖ := by linarith
    have hkern := ratioFringe_kernel hmodel X G j hj hjs hjr x₀ x hx₀ hratio v hearly hmid p
      (ratioFringe_bin hwin hp) hRdiff hq0' hqx hqpos
    have hratio_y : ‖additiveSmallArgs hmodel X G
        (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v, complexOrdinaryPart x) 0‖ ^
          X.denominator * binAnchor p < 64 * ‖q (g x, complexOrdinaryPart x)‖ := by
      rw [hgq x]
      exact hkern
    have han := hkernel_an (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v,
      (g x, complexOrdinaryPart x)) hy hqroom p hqanchor hratio_y
    refine ⟨han, ?_⟩
    have htarget := additiveGeomOrdDomain_subset_target X G hy.1
    have hsum := norm_frozenOuterFringeSum_le X G word sign n' π hπ p
      (q (g x, complexOrdinaryPart x))
      (additiveSmallArgs hmodel X G
        (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v, complexOrdinaryPart x))
      (chartBoundedOrd G (complexOrdinaryPart x))
      (invClockQ hmodel X G
        (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v, complexOrdinaryPart x))
      hqroom hqanchor hy.2.2.2 htarget.1.2 hratio_y hinv
    calc
      _ = ‖U (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v, complexOrdinaryPart x)‖ *
          ‖∑ r ∈ Finset.range (binOrderOuter X G word sign n' p),
            X.fringe word sign n' π r (binAnchor p) (q (g x, complexOrdinaryPart x))
              (additiveSmallArgs hmodel X G
                (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v,
                  complexOrdinaryPart x))
              (chartBoundedOrd G (complexOrdinaryPart x)) *
            invClockQ hmodel X G
              (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v,
                complexOrdinaryPart x) ^ r‖ := norm_mul _ _
      _ ≤ M₀ := mul_le_mul (hUbd _ hmid) hsum (norm_nonneg _) hM
      _ ≤ M₀ * Real.exp (c * t) :=
          le_mul_of_one_le_right hM₀ (Real.one_le_exp (mul_nonneg hc ht))
  · intro x hx u
    exact ((hlocal x hx).2.1 u).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left c₁ c₂) ht)) (by linarith))

end Hilbert16.AdditiveA
