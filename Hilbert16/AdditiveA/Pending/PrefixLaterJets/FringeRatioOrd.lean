import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.FringeRooms
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.GeomArguments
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
/-! # The anchor ratio of an ordinary inner clock where the outer slot is actual -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The `d`-th power of the norm of the charge power `q ^ (1/d)` equals `‖q‖`. -/
private lemma norm_chargePower_one_pow_eq (d : ℕ) (hd : 0 < d) (q : ℂ) :
    ‖chargePower d 1 q‖ ^ d = ‖q‖ := by
  have hc : chargePower d 1 q = q ^ (((1 : ℝ) / d : ℝ) : ℂ) := by
    simp [chargePower]
  rw [hc, Complex.norm_cpow_real, one_div,
    Real.rpow_inv_natCast_pow (norm_nonneg _) (Nat.pos_iff_ne_zero.mp hd)]

/-- The `d`-th power of the norm of `exp ((-1/d) log (1 + θ))` equals `‖1 + θ‖⁻¹` when `1 + θ ≠ 0`. -/
private lemma norm_unitPower_pow_eq (d : ℕ) (hd : 0 < d) (θ : ℂ) (hθ : 1 + θ ≠ 0) :
    ‖unitPower (-1 / (d : ℝ)) θ‖ ^ d = ‖1 + θ‖⁻¹ := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold unitPower
  rw [Complex.norm_exp, ← Real.exp_nat_mul]
  have hre : ((((-1 / (d : ℝ)) : ℝ) : ℂ) * Complex.log (1 + θ)).re =
      (-1 / (d : ℝ)) * Real.log ‖1 + θ‖ := by
    rw [Complex.re_ofReal_mul, Complex.log_re]
  rw [hre]
  have he : (d : ℝ) * ((-1 / (d : ℝ)) * Real.log ‖1 + θ‖) = -Real.log ‖1 + θ‖ := by
    field_simp
  rw [he, Real.exp_neg, Real.exp_log (norm_pos_iff.mpr hθ)]

/-- The `d`-th power of the norm of `exp (-(1/d) L)` equals `exp (-Re L)`. -/
private lemma norm_exp_slot_pow_eq (d : ℕ) (hd : 0 < d) (L : ℂ) :
    ‖Complex.exp (-(1 / (d : ℂ)) * L)‖ ^ d = Real.exp (-L.re) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hc : -(1 / (d : ℂ)) = (((-(1 / (d : ℝ))) : ℝ) : ℂ) := by simp
  rw [Complex.norm_exp, ← Real.exp_nat_mul, hc, Complex.re_ofReal_mul]
  congr 1
  field_simp

/-- For an ordinary inner clock, at a point of the wide room whose outer inverse slot `h_Q` is the actual argument
at an input `y` with `16 Re log (A₀ Z_i)(y)` within `4` of `p`, the anchor ratio of the bin `p` holds with room.

Proof sketch: ordinary case of `additiveSmallArgs` (`PrefixShiftsBase.lean:1520`):
`ζ₀ = chargePower d 1 q · y'_{hQ} · unitPower (-1/d) Θ_Q` with `q := chartClock0Ord G y'.2`, so
`‖ζ₀‖^d = ‖q‖ · ‖y'_{hQ}‖^d · ‖1 + Θ_Q‖⁻¹` (`chargePower d 1 q = exp ((1/d) log q)`, `unitPower α θ = exp (α log (1 + θ))`,
`Complex.abs_exp`, `Complex.re_log`; `q ≠ 0` by `ordinary_clock0_mem_innerRoom_on_geomOrd`). With
`y'_{hQ} = exp (-(1/d) outerLeadLog y)` (`additiveGeom_argument_formulas`), `‖y'_{hQ}‖^d = exp (-Re outerLeadLog y)`, and
`binAnchor p ≤ e^{1/4} exp (Re outerLeadLog y)` (bin window), `‖Θ_Q‖ < 1/8` (wide room): the left side is at most
`(8/7) e^{1/4} ‖q‖ < 64 ‖q‖`. Source: `06-additive.tex:1077–1078,1321–1335`. -/
theorem additiveFringeRatio_ordinary (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hc : G.clockExpression 0 = .ordinary v)
    (y : ComplexSpace (n + k)) (p : ℤ) (y' : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n)
    (hwide : y' ∈ additiveGeomWideRoom hmodel X G)
    (hslot : y'.1 (slotHQ m) = (additiveGeomPresentation hmodel X G).argument (slotHQ m) y)
    (hwin : |16 * (outerLeadLog hmodel G y).re - p| ≤ 4) :
    ‖additiveSmallArgs hmodel X G y' 0‖ ^ X.denominator * binAnchor p < 64 * ‖chartClock0Ord G y'.2‖ := by
  -- the clock is nonzero, since the ordinary inner clock lies in the slit plane
  have hwd : y'.2 ∈ additiveGeomOrdDomain X G := hwide.1
  have hq0 : chartClock0Ord G y'.2 ≠ 0 := by
    intro h0
    have hs := (ordinary_clock0_mem_innerRoom_on_geomOrd X G hc true hwd).2
    rw [h0] at hs
    exact Complex.zero_notMem_slitPlane hs
  have hqpos : 0 < ‖chartClock0Ord G y'.2‖ := norm_pos_iff.mpr hq0
  -- the small argument in the ordinary case
  have hζ : additiveSmallArgs hmodel X G y' 0 =
      chargePower X.denominator 1 (chartClock0Ord G y'.2) * y'.1 (slotHQ m) *
        unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G y') := by
    unfold additiveSmallArgs
    rw [hc]
    rfl
  -- the outer inverse slot, from the argument formulas
  have hA := (additiveGeom_argument_formulas hmodel X G y).1
  have hh : y'.1 (slotHQ m) =
      Complex.exp (-(1 / (X.denominator : ℂ)) * outerLeadLog hmodel G y) :=
    hslot.trans hA
  -- the wide room bounds the unit power argument
  have hθ : ‖additiveThetaQ hmodel G y'‖ < 1 / 8 := hwide.2.1
  have hlow : 7 / 8 ≤ ‖1 + additiveThetaQ hmodel G y'‖ := by
    have h := norm_sub_le (1 + additiveThetaQ hmodel G y') (additiveThetaQ hmodel G y')
    have e : (1 + additiveThetaQ hmodel G y') - additiveThetaQ hmodel G y' = 1 := by ring
    rw [e, norm_one] at h
    linarith
  have hne : 1 + additiveThetaQ hmodel G y' ≠ 0 := norm_pos_iff.mp (by linarith)
  have hQinv : ‖1 + additiveThetaQ hmodel G y'‖⁻¹ ≤ 2 := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith : (1 / 2 : ℝ) ≤ ‖1 + additiveThetaQ hmodel G y'‖)
    exact h.trans (by norm_num)
  -- the anchor window, against the outer lead log
  have hexp : Real.exp (-(outerLeadLog hmodel G y).re) * binAnchor p ≤ Real.exp (1 / 4) := by
    unfold binAnchor
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hw := abs_le.mp hwin
    linarith [hw.1, hw.2]
  have he3 : Real.exp (1 / 4) < 3 :=
    lt_of_lt_of_le (Real.exp_bound_div_one_sub_of_interval' (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)) (by norm_num)
  -- the anchor ratio, reduced to real numbers
  have hnorm : ‖additiveSmallArgs hmodel X G y' 0‖ ^ X.denominator =
      ‖chartClock0Ord G y'.2‖ * Real.exp (-(outerLeadLog hmodel G y).re) *
        ‖1 + additiveThetaQ hmodel G y'‖⁻¹ := by
    rw [hζ, hh]
    simp only [norm_mul, mul_pow]
    rw [norm_chargePower_one_pow_eq X.denominator X.denominator_pos,
      norm_exp_slot_pow_eq X.denominator X.denominator_pos,
      norm_unitPower_pow_eq X.denominator X.denominator_pos _ hne]
  rw [hnorm]
  have hEB : 0 ≤ Real.exp (-(outerLeadLog hmodel G y).re) * binAnchor p :=
    (mul_pos (Real.exp_pos _) (binAnchor_pos p)).le
  have h1 : ‖1 + additiveThetaQ hmodel G y'‖⁻¹ *
      (Real.exp (-(outerLeadLog hmodel G y).re) * binAnchor p) ≤ 2 * 3 :=
    mul_le_mul hQinv (hexp.trans he3.le) hEB (by norm_num)
  have h2 : ‖chartClock0Ord G y'.2‖ *
      (‖1 + additiveThetaQ hmodel G y'‖⁻¹ *
        (Real.exp (-(outerLeadLog hmodel G y).re) * binAnchor p)) ≤
      ‖chartClock0Ord G y'.2‖ * (2 * 3) :=
    mul_le_mul_of_nonneg_left h1 hqpos.le
  have e : ‖chartClock0Ord G y'.2‖ * Real.exp (-(outerLeadLog hmodel G y).re) *
      ‖1 + additiveThetaQ hmodel G y'‖⁻¹ * binAnchor p =
      ‖chartClock0Ord G y'.2‖ *
        (‖1 + additiveThetaQ hmodel G y'‖⁻¹ *
          (Real.exp (-(outerLeadLog hmodel G y).re) * binAnchor p)) := by
    ring
  rw [e]
  linarith

end Hilbert16.AdditiveA
