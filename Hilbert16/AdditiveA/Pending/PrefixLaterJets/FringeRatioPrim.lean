import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.FringeRooms
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.GeomArguments
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.ThetaInnerPoint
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
/-! # The anchor ratio of a primary inner clock where the ratio slot is actual -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The norm of a unit power is the exponential of the real logarithm of the norm of `1 + θ`. -/
private lemma fringeRatio_norm_unitPower (α : ℝ) (θ : ℂ) :
    ‖unitPower α θ‖ = Real.exp (α * Real.log ‖1 + θ‖) := by
  unfold unitPower
  rw [Complex.norm_exp, Complex.re_ofReal_mul, Complex.log_re]

/-- The `d`-th power of the norm of a unit power with exponent `s / d` is `exp (s log ‖1 + θ‖)`. -/
private lemma fringeRatio_norm_unitPower_pow {d : ℕ} (hd : 0 < d) (s : ℝ) (θ : ℂ) :
    ‖unitPower (s / d) θ‖ ^ d = Real.exp (s * Real.log ‖1 + θ‖) := by
  rw [fringeRatio_norm_unitPower, ← Real.exp_nat_mul]
  congr 1
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

/-- The `d`-th power of the norm of `exp ((1 / d) z)` is the exponential of the real part of `z`. -/
private lemma fringeRatio_norm_exp_pow {d : ℕ} (hd : 0 < d) (z : ℂ) :
    ‖Complex.exp ((1 / (d : ℂ)) * z)‖ ^ d = Real.exp z.re := by
  have hcast : (1 / (d : ℂ)) = ((1 / (d : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.norm_exp, Complex.re_ofReal_mul, ← Real.exp_nat_mul]
  congr 1
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

/-- A bound `‖θ‖ < 1 / 8` gives `7 / 8 ≤ ‖1 + θ‖ ≤ 9 / 8`. -/
private lemma fringeRatio_norm_one_add {θ : ℂ} (h : ‖θ‖ < 1 / 8) :
    7 / 8 ≤ ‖1 + θ‖ ∧ ‖1 + θ‖ ≤ 9 / 8 := by
  have hA := norm_add_le (1 : ℂ) θ
  have hB := norm_add_le (1 + θ) (-θ)
  rw [show (1 + θ) + -θ = 1 by ring, norm_neg, norm_one] at hB
  rw [norm_one] at hA
  constructor <;> linarith

/-- The real inequality that closes the anchor ratio. -/
private lemma fringeRatio_real_bound (eA eL eq B N1 N2 N3 : ℝ) (hA : 0 < eA) (hL : 0 < eL)
    (hq3 : eq ≤ 3) (hB0 : 0 ≤ B) (hB : B ≤ eL * eq)
    (hN1 : 7 / 8 ≤ N1 ∧ N1 ≤ 9 / 8) (hN2 : 7 / 8 ≤ N2) (hN3 : 7 / 8 ≤ N3) :
    eA / eL * N1 * N2⁻¹ * B < 64 * (N3 * eA) := by
  obtain ⟨hN1lo, hN1hi⟩ := hN1
  have hN2pos : 0 < N2 := by linarith
  have hL' : eL ≠ 0 := hL.ne'
  have hN2inv : N2⁻¹ ≤ 8 / 7 := by
    rw [inv_eq_one_div, div_le_iff₀ hN2pos]
    linarith
  have hN2inv0 : 0 ≤ N2⁻¹ := inv_nonneg.mpr hN2pos.le
  have hterm : eA / eL * B ≤ 3 * eA := by
    have h1 : eA / eL * B ≤ eA / eL * (eL * eq) :=
      mul_le_mul_of_nonneg_left hB (div_nonneg hA.le hL.le)
    have h2 : eA / eL * (eL * eq) = eA * eq := by
      field_simp
    have h3 : eA * eq ≤ eA * 3 := mul_le_mul_of_nonneg_left hq3 hA.le
    linarith
  have hprod : N1 * N2⁻¹ ≤ 9 / 7 := by
    have h1 : N1 * N2⁻¹ ≤ 9 / 8 * (8 / 7) :=
      mul_le_mul hN1hi hN2inv hN2inv0 (by norm_num)
    linarith
  have hnn : 0 ≤ eA / eL * B := mul_nonneg (div_nonneg hA.le hL.le) hB0
  have hmain : N1 * N2⁻¹ * (eA / eL * B) ≤ 9 / 7 * (3 * eA) :=
    mul_le_mul hprod hterm hnn (by norm_num)
  have hN3eA : 7 / 8 * eA ≤ N3 * eA := mul_le_mul_of_nonneg_right hN3 hA.le
  have hlhs : eA / eL * N1 * N2⁻¹ * B = N1 * N2⁻¹ * (eA / eL * B) := by ring
  rw [hlhs]
  linarith

/-- For a primary inner clock, the small argument `ζ₀` is the ratio slot times the two unit powers. -/
private lemma fringeRatio_smallArgs_zero_primary (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n) {r0 : Fin G.primaryCount}
    (hc : G.clockExpression 0 = .primary r0) :
    additiveSmallArgs hmodel X G y 0 =
      y.1 (slotRho m) * unitPower (1 / (X.denominator : ℝ)) (additiveThetaInner G y) *
        unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G y) := by
  unfold additiveSmallArgs
  simp only [hc]
  rfl

/-- For a primary inner clock, at a point of the wide room whose ratio slot `ρ` is the actual argument at an input
`y` with `16 Re log (A₀ Z_i)(y)` within `4` of `p` and small inner unit perturbation at the geometric point, the
anchor ratio of the bin `p` holds with room at the actual inner clock.

Proof sketch: primary case of `additiveSmallArgs` (`PrefixShiftsBase.lean:1520`):
`ζ₀ = y'_ρ · unitPower (1/d) Θ_q · unitPower (-1/d) Θ_Q`, so `‖ζ₀‖^d = ‖y'_ρ‖^d ‖1 + Θ_q(y')‖ ‖1 + Θ_Q(y')‖⁻¹`
(`unitPower α θ = exp (α log (1 + θ))`). With `y'_ρ = exp ((1/d)(innerLeadLog y − outerLeadLog y))`
(`additiveGeom_argument_formulas`), `‖y'_ρ‖^d = exp (Re innerLeadLog y − Re outerLeadLog y)`; the inner clock is
`chartClock0Val G y = (1 + Θ_q(geomPoint y)) exp (innerLeadLog y)` (`one_add_additiveThetaInner_geomPoint`,
`Pending/PrefixLeadJets/ThetaInnerPoint.lean`), `‖Θ_q(geomPoint y)‖ < 1/8` (`hθ`), `‖Θ_q(y')‖, ‖Θ_Q(y')‖ < 1/8` (wide
room) and `binAnchor p ≤ e^{1/4} exp (Re outerLeadLog y)` (bin window): the left side is at most
`(9/8)(8/7)(8/7) e^{1/4} ‖chartClock0Val G y‖ < 64 ‖chartClock0Val G y‖`. Source: `06-additive.tex:1077–1078,1321–1335`. -/
theorem additiveFringeRatio_primary (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (y : ComplexSpace (n + k)) (p : ℤ) (y' : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n)
    (hwide : y' ∈ additiveGeomWideRoom hmodel X G)
    (hslot : y'.1 (slotRho m) = (additiveGeomPresentation hmodel X G).argument (slotRho m) y)
    (hθ : ‖additiveThetaInner G (additiveGeomPoint hmodel X G y)‖ < 1 / 8)
    (hwin : |16 * (outerLeadLog hmodel G y).re - p| ≤ 4) :
    ‖additiveSmallArgs hmodel X G y' 0‖ ^ X.denominator * binAnchor p < 64 * ‖chartClock0Val G y‖ := by
  have hdn : 0 < X.denominator := X.denominator_pos
  obtain ⟨-, hQ, hq, -⟩ := hwide
  have hrho : (additiveGeomPresentation hmodel X G).argument (slotRho m) y =
      Complex.exp ((1 / (X.denominator : ℂ)) *
        (innerLeadLog G r0 y - outerLeadLog hmodel G y)) :=
    ((additiveGeom_argument_formulas hmodel X G y).2.2.2.2 r0 hc).2.2.1
  have hgeom : 1 + additiveThetaInner G (additiveGeomPoint hmodel X G y) =
      chartClock0Val G y * Complex.exp (-innerLeadLog G r0 y) :=
    one_add_additiveThetaInner_geomPoint hmodel X G y hc
  have hN1 := fringeRatio_norm_one_add hq
  have hN2 := (fringeRatio_norm_one_add hQ).1
  have hN3 := (fringeRatio_norm_one_add hθ).1
  have hZ : ‖chartClock0Val G y‖ =
      ‖1 + additiveThetaInner G (additiveGeomPoint hmodel X G y)‖ *
        Real.exp (innerLeadLog G r0 y).re := by
    rw [hgeom, norm_mul, Complex.norm_exp, Complex.neg_re, mul_assoc, ← Real.exp_add]
    simp
  have hB : binAnchor p ≤ Real.exp (outerLeadLog hmodel G y).re * Real.exp (1 / 4) := by
    rw [← Real.exp_add]
    unfold binAnchor
    apply Real.exp_le_exp.mpr
    obtain ⟨h1, -⟩ := abs_le.mp hwin
    linarith
  have hexp : Real.exp (1 / 4) ≤ 3 := by
    have h := Real.add_one_le_exp (-(1 / 4 : ℝ))
    have hprod : Real.exp (1 / 4) * Real.exp (-(1 / 4)) = 1 := by
      rw [← Real.exp_add]
      norm_num
    have hE := Real.exp_pos (1 / 4 : ℝ)
    nlinarith
  have hN1pos : 0 < ‖1 + additiveThetaInner G y'‖ := by linarith [hN1.1]
  have hN2pos : 0 < ‖1 + additiveThetaQ hmodel G y'‖ := by linarith
  rw [fringeRatio_smallArgs_zero_primary hmodel X G y' hc, hslot, hrho, norm_mul, norm_mul,
    mul_pow, mul_pow, fringeRatio_norm_exp_pow hdn, fringeRatio_norm_unitPower_pow hdn,
    fringeRatio_norm_unitPower_pow hdn, hZ, Complex.sub_re, one_mul, neg_one_mul, Real.exp_neg,
    Real.exp_log hN1pos, Real.exp_log hN2pos, Real.exp_sub]
  exact fringeRatio_real_bound _ _ _ _ _ _ _ (Real.exp_pos _) (Real.exp_pos _) hexp
    (binAnchor_pos p).le hB hN1 hN2 hN3

end Hilbert16.AdditiveA
