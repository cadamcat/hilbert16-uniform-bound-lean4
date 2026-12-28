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
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.PrefixSupport
/-! # Inverse inner clocks at frozen anchors -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The positive rescaling of the dependency row of the primary leading
node has the same first index. Thus the inner inverse-power slot is retained
and is unchanged by
an early-slot perturbation. Expand its shift and ordinary factor using the
primary clock identity: its denominator-th power has norm
`exp (-(innerLeadLog G r₀ x).re)`. The wide-room correction has norm below
`1/8`, giving denominator norm at least `7/8`. The four-anchor window gives
`exp(p/16 - Re innerLeadLog) ≤ exp(1/2) ≤ 2`. Multiply these bounds.
Source: `06-additive.tex:1209–1230,1279–1384,1436–1450`. -/
theorem norm_invClockInner_frozenAnchor_le (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r₀ : Fin G.primaryCount) (hc : G.clockExpression 0 = .primary r₀)
    (j : ℕ) (hjs : j ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r₀))))
    (x : ComplexSpace (n + k)) (v : Fin (5 + 6 * m) → ℂ)
    (hv : ∀ u, ¬ (additiveGeomPresentation hmodel X G).Early j u → v u = 0)
    (hwide : (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v,
      complexOrdinaryPart x) ∈ additiveGeomWideRoom hmodel X G)
    (L₀ : ℝ) (p : ℤ)
    (hwin : |16 * (innerLeadLog G r₀ x).re - 16 * L₀| < 1 / 2)
    (hp : p ∈ Finset.Icc (⌊16 * L₀⌋ - 1) (⌊16 * L₀⌋ + 2)) :
    ‖invClockInner X G
      (((additiveGeomPresentation hmodel X G).pointAt j x).1 + v,
        complexOrdinaryPart x)‖ ≤ 4 / binAnchor p := by
  classical
  let P := additiveGeomPresentation hmodel X G
  let E := additiveChartExtension G
  let P0 := G.primary r₀
  let l := primaryLead P0
  have hcoeff : 0 < exponentOfCoordinates m (F.coefficient l) :=
    (dependent_coeff_pos_local (primaryLead_not_free_local P0)).1
  have hds : 0 < 1 / (X.denominator : ℝ) :=
    one_div_pos.mpr (Nat.cast_pos.mpr X.denominator_pos)
  have hfirst : flagFirstIndex ((1 / (X.denominator : ℝ)) • F.coefficient l) =
      flagFirstIndex (F.coefficient l) :=
    (smul_pos_of_pos_local hds hcoeff).2
  have hnot : ¬ P.Early j (slotHq m) := by
    change ¬ flagFirstIndex (additiveGeomExponent hmodel X G (slotHq m)) < j
    have hexp : additiveGeomExponent hmodel X G (slotHq m) =
        (1 / (X.denominator : ℝ)) • F.coefficient l := by
      simp [additiveGeomExponent, slotHq, additiveGeomScalarExp, hc, P0, l]
    rw [hexp, hfirst]
    exact not_lt.mpr hjs
  have hslot : ((P.pointAt j x).1 + v) (slotHq m) = P.argument (slotHq m) x := by
    simp [FlagPresentation.pointAt, hnot, hv _ hnot]
  have harg : P.argument (slotHq m) x =
      Complex.exp (-(1 / (X.denominator : ℂ)) * innerLeadLog G r₀ x) := by
    change Complex.exp (-∑ t : Fin m,
        if 0 ≤ t.val then
          (additiveGeomExponent hmodel X G (slotHq m) t : ℂ) * flagScales E x t else 0) *
      additiveGeomFactor hmodel X G (slotHq m) (complexOrdinaryPart x) = _
    simp only [Nat.zero_le, ite_true]
    have hexp : additiveGeomExponent hmodel X G (slotHq m) =
        (1 / (X.denominator : ℝ)) • F.coefficient l := by
      simp [additiveGeomExponent, slotHq, additiveGeomScalarExp, hc, P0, l]
    have hfac : additiveGeomFactor hmodel X G (slotHq m) (complexOrdinaryPart x) =
        Complex.exp (-(1 / (X.denominator : ℂ)) *
          ((Real.log (P0.coefficient l) : ℂ) + E.background (complexOrdinaryPart x) l)) := by
      simp [additiveGeomFactor, slotHq, additiveGeomScalarFactor, hc, E, P0, l]
    rw [hexp, hfac]
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, ← Complex.exp_add]
    congr 1
    dsimp [innerLeadLog, nodeScaleLog, E, P0, l]
    ring
  have hd : (X.denominator : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt X.denominator_pos)
  have hpower : ‖((P.pointAt j x).1 + v) (slotHq m) ^ X.denominator‖ =
      Real.exp (-(innerLeadLog G r₀ x).re) := by
    rw [hslot, harg, ← Complex.exp_nat_mul]
    have heq : (X.denominator : ℂ) *
        (-(1 / (X.denominator : ℂ)) * innerLeadLog G r₀ x) =
          -innerLeadLog G r₀ x := by field_simp
    rw [heq, Complex.norm_exp, Complex.neg_re]
  let y := ((P.pointAt j x).1 + v, complexOrdinaryPart x)
  have htheta : ‖additiveThetaInner G y‖ < 1 / 8 := hwide.2.2.1
  have hden : (7 / 8 : ℝ) ≤ ‖1 + additiveThetaInner G y‖ := by
    have htri : (1 : ℝ) ≤ ‖1 + additiveThetaInner G y‖ +
        ‖additiveThetaInner G y‖ := by
      simpa using norm_sub_le (1 + additiveThetaInner G y) (additiveThetaInner G y)
    linarith
  have hnorm : ‖invClockInner X G y‖ ≤
      Real.exp (-(innerLeadLog G r₀ x).re) * (8 / 7) := by
    unfold invClockInner
    rw [norm_mul, norm_inv, hpower]
    have hinv : ‖1 + additiveThetaInner G y‖⁻¹ ≤ (7 / 8 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hden
    exact mul_le_mul_of_nonneg_left (by norm_num at hinv ⊢; exact hinv)
      (Real.exp_nonneg _)
  have hp' : (p : ℝ) ≤ (⌊16 * L₀⌋ : ℝ) + 2 := by
    exact_mod_cast (Finset.mem_Icc.mp hp).2
  have hdiff : (p : ℝ) / 16 - (innerLeadLog G r₀ x).re ≤ 1 / 2 := by
    have hfloor := Int.floor_le (16 * L₀)
    have hw := (abs_lt.mp hwin).1
    linarith
  have hehalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    convert Real.exp_bound_div_one_sub_of_interval
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) using 1 <;> norm_num
  have he : Real.exp ((p : ℝ) / 16 - (innerLeadLog G r₀ x).re) ≤ 2 :=
    (Real.exp_le_exp.mpr hdiff).trans hehalf
  apply (le_div_iff₀ (binAnchor_pos p)).mpr
  calc
    ‖invClockInner X G y‖ * binAnchor p ≤
        (Real.exp (-(innerLeadLog G r₀ x).re) * (8 / 7)) * binAnchor p :=
      mul_le_mul_of_nonneg_right hnorm (binAnchor_pos p).le
    _ = (8 / 7) * Real.exp ((p : ℝ) / 16 - (innerLeadLog G r₀ x).re) := by
      dsimp [binAnchor]
      rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ (8 / 7 : ℝ) * 2 := mul_le_mul_of_nonneg_left he (by norm_num)
    _ ≤ 4 := by norm_num

end Hilbert16.AdditiveA
