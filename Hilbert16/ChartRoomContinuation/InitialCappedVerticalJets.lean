import Hilbert16.ChartRoomContinuation.InitialCappedLargeVertical
import Hilbert16.ChartRoomContinuation.InitialCappedSectorRate
import Hilbert16.ChartRoomContinuation.InitialCappedSmallRatio
import Hilbert16.ChartRoomContinuation.InitialCappedSmallVertical
import Hilbert16.FlagPaths.CxCapAux
import Hilbert16.FlagPaths.CxCapped
import Hilbert16.FlagPaths.CxFree
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealCap
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.RealFree
import Hilbert16.FlagPaths.TowerCompare
import Hilbert16.FlagPaths.VertCalc
/-! # Second vertical jets of the capped free gap -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.FlagPaths

/-- The two real gap jets control the second vertical jets of the entire
cap. A comparable or saturated input uses the first gap rate for the
sector condition. A small input uses the second gap jet to bound the
derivatives of the complex input-to-cap ratio.
Source: `02-flags.tex:305–322,389–407,426–447,470–492`. -/
theorem initialCapped_vertical_jets_exists {J K W : ℝ} (realCap : 0 ≤ J)
    (verticalCap : 0 ≤ K) (_width : 0 ≤ W) (p q : ℕ) :
    ∃ (C floor : ℝ) (power : ℕ), 0 ≤ C ∧
      ∀ {U : Set ℝ}, IsOpen U → ∀ {x₀ a τ : ℝ} {f : ℝ → ℝ} {G : ℝ → ℂ}
        {u left Λ : ℝ}, 0 < x₀ → 0 < τ → Smooth f →
        let gap := capFun x₀ a τ f u
        let childRate := deriv f u
        1 ≤ gap → gap ≤ left → floor ≤ left → floor ≤ f u →
        32 ≤ childRate → f u / 2 ≤ childRate → left / 2 ≤ Λ →
        |deriv (deriv f) u| ≤ childRate ^ 2 / 16 →
        JetsAt 2 J p (capFun x₀ a τ f) u →
        VSm G U → VJ 2 (K * f u * plog q (f u)) G U →
        (∀ w ∈ U, |w| * Λ ≤ W ∧ |w| ≤ 1 / 4 ∧
          |(G w).re - f u| ≤ 1 / 4 ∧ |(G w).im - w * childRate| ≤ 1 / 4 ∧
          ‖deriv G w - Complex.I * (childRate : ℂ)‖ ≤ childRate / 4) →
        let X := vexp x₀ (u - a)
        let Y (w : ℝ) := (τ : ℂ) * Complex.exp (G w)
        VJ 2 (C * gap * plog power gap)
          (fun w => Y w * (1 - Complex.exp (-(X w / Y w)))) U := by
  let A := max 1 (162 * J)
  obtain ⟨largeC, largePower, largeNonnegative, largeBound⟩ :=
    initialLargeCap_vertical_jets_exists verticalCap (show 1 ≤ A from le_max_left _ _) 2 p q
  obtain ⟨angleFloor, angleSmall⟩ := initialCap_child_angle_of_gap_rate_exists (W := W) realCap p
  obtain ⟨jetFloor, jetSmall⟩ := eventually_atTop.mp (eventually_mul_plog_le_sq (4 * K) q)
  let floor := max 1 (max angleFloor jetFloor)
  let smallC := 16 * (32 * (161 + 160 * J) ^ 2 + 2)
  let smallPower := p + p
  let C := max smallC largeC
  let power := max smallPower largePower
  refine ⟨C, floor, power, largeNonnegative.trans (le_max_right _ _), ?_⟩
  intro U openU x₀ a τ f G u left Λ hx hτ smooth gap childRate gapOne gapBelow leftFloor fFloor
    fast childLower leftRate slow realJets smoothG jetsG close X Y
  let x := expGap x₀ a u
  let y := τ * Real.exp (f u)
  let ratio := x / y
  have xPositive : 0 < x := expGap_pos hx a u
  have yPositive : 0 < y := capValue_pos hτ u
  have ratioNonnegative : 0 ≤ ratio := div_nonneg xPositive.le yPositive.le
  have fOne : 1 ≤ f u := (le_max_left _ _).trans fFloor
  have minBound : min x y ≤ 2 * gap := by
    have lower : min x y / 2 ≤ gap := capFun_lower (a := a) (f := f) hx hτ u
    linarith only [lower]
  have xNorm (w : ℝ) : ‖X w‖ = x := by
    change ‖vexp x₀ (u - a) w‖ = _
    simp only [norm_vexp, abs_of_pos hx, x, expGap]
  have cNonzero : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have yNonzero (w : ℝ) : Y w ≠ 0 := mul_ne_zero cNonzero (Complex.exp_ne_zero _)
  have yNorm (w : ℝ) : ‖Y w‖ = τ * Real.exp (G w).re := by
    change ‖(τ : ℂ) * Complex.exp (G w)‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ, Complex.norm_exp]
  have yBounds (w : ℝ) (hw : w ∈ U) : y / 2 ≤ ‖Y w‖ ∧ ‖Y w‖ ≤ 2 * y := by
    have re := abs_le.mp (close w hw).2.2.1
    have eSmall := exp_half_le_two
    have eInverse : 1 / 2 ≤ Real.exp (-(1 / 2)) := by
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
      linarith only [eSmall]
    have lower := Real.exp_le_exp.mpr (show f u - 1 / 2 ≤ (G w).re by linarith only [re.1])
    have upper := Real.exp_le_exp.mpr (show (G w).re ≤ f u + 1 / 2 by linarith only [re.2])
    rw [show Real.exp (f u - 1 / 2) = Real.exp (f u) * Real.exp (-(1 / 2)) by
      rw [← Real.exp_add, sub_eq_add_neg]] at lower
    rw [Real.exp_add] at upper
    rw [yNorm]
    have h₁ := mul_le_mul_of_nonneg_left lower hτ.le
    have h₂ := mul_le_mul_of_nonneg_left upper hτ.le
    have h₃ := mul_le_mul_of_nonneg_left eInverse yPositive.le
    have h₄ := mul_le_mul_of_nonneg_left eSmall yPositive.le
    change y / 2 ≤ τ * Real.exp (G w).re ∧ τ * Real.exp (G w).re ≤ 2 * y
    dsimp only [y] at h₁ h₂ h₃ h₄ ⊢
    constructor <;> linarith only [h₁, h₂, h₃, h₄]
  have ySize (w : ℝ) (hw : w ∈ U) : ‖X w / Y w‖ ≤ 2 * ratio := by
    rw [norm_div, xNorm]
    have smaller : 0 < y / 2 := by positivity
    refine (div_le_div_of_nonneg_left xPositive.le smaller (yBounds w hw).1).trans_eq ?_
    dsimp only [ratio]
    field_simp [yPositive.ne']
    <;> ring
  have xAll (w : ℝ) (hw : w ∈ U) (r : ℕ) (hr : r ≤ 2) :
      ‖iteratedDeriv r X w‖ ≤ ‖X w‖ := by
    change ‖iteratedDeriv r (vexp x₀ (u - a)) w‖ ≤ _
    rw [iteratedDeriv_vexp, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  have xDerivative (w : ℝ) (hw : w ∈ U) : HasDerivAt X (Complex.I * X w) w := by
    have smooth := (vexp_smooth x₀ (u - a) U).contDiffAt openU hw 1
    have h := (smooth.differentiableAt (by norm_num)).hasDerivAt
    rw [← iteratedDeriv_one, iteratedDeriv_vexp, pow_one] at h
    exact h
  by_cases large : (1 / 4 : ℝ) ≤ ratio
  · have gapRate := (le_abs_self _).trans (realJets 1 le_rfl (by norm_num))
    rw [iteratedDeriv_one] at gapRate
    have child := initialCap_child_rate_of_gap_rate hx hτ smooth (by linarith only [fast]) large gapRate
    have fBound : f u ≤ A * plog p gap := by
      have pay := mul_le_mul_of_nonneg_left (le_max_right 1 (162 * J)) (plog_nonneg gapOne p)
      linarith only [childLower, child, pay]
    have scale (w : ℝ) (hw : w ∈ U) : min ‖X w‖ ‖Y w‖ ≤ 4 * gap := by
      rw [xNorm]
      rcases le_total x y with left | right
      · have h : x ≤ 2 * gap := by simpa only [min_eq_left left] using minBound
        linarith only [min_le_left x ‖Y w‖, h, gapOne]
      · have h : y ≤ 2 * gap := by simpa only [min_eq_right right] using minBound
        linarith only [min_le_right x ‖Y w‖, (yBounds w hw).2, h]
    have sector (w : ℝ) (hw : w ∈ U) (_ : ‖Y w‖ ≤ 2 * ‖X w‖) :
        ‖X w / Y w‖ / 2 ≤ (X w / Y w).re := by
      have late : angleFloor ≤ left := (le_max_left _ _).trans ((le_max_right _ _).trans leftFloor)
      have angle := angleSmall hx hτ smooth late gapOne gapBelow leftRate
        (close w hw).1 (by linarith only [fast]) large gapRate
      have approx := (close w hw).2.2.2.1
      have small : |w - (G w).im| ≤ 1 := by
        have h := abs_sub w ((G w).im)
        have im : |(G w).im| ≤ 1 / 2 := by
          calc
            _ ≤ |(G w).im - w * childRate| + |w * childRate| := by
              have h := abs_add_le ((G w).im - w * childRate) (w * childRate)
              rwa [sub_add_cancel] at h
            _ ≤ _ := by
              rw [abs_mul, abs_of_nonneg (by linarith only [fast] : 0 ≤ childRate)]
              linarith only [approx, angle]
        linarith only [h, im, (close w hw).2.1]
      have ratioEq : X w / Y w = ((x₀ / τ : ℝ) : ℂ) *
          Complex.exp ((((u - a : ℝ) : ℂ) + Complex.I * w) - G w) := by
        change vexp x₀ (u - a) w / ((τ : ℂ) * Complex.exp (G w)) = _
        rw [vexp, Complex.exp_sub]
        push_cast
        field_simp [cNonzero, Complex.exp_ne_zero]
        <;> ring
      rw [ratioEq]
      apply re_ge_of_im _ (div_pos hx hτ)
      simpa only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add] using small
    have bound := largeBound openU cNonzero (vexp_smooth x₀ (u - a) U) smoothG gapOne fOne
      fBound xAll jetsG scale sector
    refine bound.mono ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans gapOne))
      (plog_mono_pow gapOne (le_max_right _ _)) (plog_nonneg gapOne _) (by
        exact mul_nonneg (largeNonnegative.trans (le_max_right _ _)) (zero_le_one.trans gapOne))
  · have small : ratio ≤ 1 / 4 := le_of_lt (lt_of_not_ge large)
    have xLe : x ≤ y := (div_le_one yPositive).mp (small.trans (by norm_num))
    have xGap : x ≤ 2 * gap := by rwa [min_eq_left xLe] at minBound
    have gapSecond := realJets 2 (by norm_num) le_rfl
    rw [iteratedDeriv_succ, iteratedDeriv_one] at gapSecond
    have realProduct := initialCap_ratio_rate_square_of_second_jet hx hτ smooth u fast slow small gapSecond
    have fastPositive : 0 < childRate := by linarith only [fast]
    have logDerivative (w : ℝ) (hw : w ∈ U) : ‖deriv G w‖ ≤ 2 * childRate := by
      have h := norm_le_insert' (deriv G w) (Complex.I * (childRate : ℂ))
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos fastPositive] at h
      linarith only [h, (close w hw).2.2.2.2, fastPositive]
    have logSecond (w : ℝ) (hw : w ∈ U) : ‖deriv (deriv G) w‖ ≤ childRate ^ 2 := by
      have h := jetsG w hw 2 (by norm_num) le_rfl
      rw [iteratedDeriv_succ, iteratedDeriv_one] at h
      have largeF : jetFloor ≤ f u := (le_max_right _ _).trans ((le_max_right _ _).trans fFloor)
      have numeric := jetSmall (f u) largeF
      have square : (f u) ^ 2 ≤ 4 * childRate ^ 2 := by
        have := pow_le_pow_left₀ (zero_le_one.trans fOne) (show f u ≤ 2 * childRate by linarith only [childLower]) 2
        nlinarith only [this]
      linarith only [h, numeric, square]
    have ratioJets := initialSmallCap_vertical_ratio_jets openU cNonzero ratioNonnegative
      (by linarith only [fast] : 1 ≤ childRate) smoothG xDerivative ySize logDerivative logSecond
    have ratioSmooth : VSm (fun w => X w / Y w) U := by
      simp only [div_eq_mul_inv]
      exact (vexp_smooth x₀ (u - a) U).mul ((smoothG.cexp.const_mul (τ : ℂ)).inv (fun w _ => yNonzero w))
    have bound := initialSmallCap_vertical_jets openU xPositive.le
      (mul_nonneg (mul_nonneg (by norm_num) ratioNonnegative) (sq_nonneg childRate))
      (vexp_smooth x₀ (u - a) U) ratioSmooth (fun w _ => (xNorm w).le)
      (fun w hw r _ hr => (xAll w hw r hr).trans (xNorm w).le)
      (fun w _ => yNonzero w) (fun w hw => (ySize w hw).trans (by linarith only [small])) ratioJets
    let h := plog p gap
    have hOne : 1 ≤ h := one_le_plog gapOne p
    have hTwo : 1 ≤ h ^ 2 := one_le_pow₀ hOne
    have coefficient : 1 + 20 * ratio * childRate ^ 2 ≤ (161 + 160 * J) * h := by
      linarith only [realProduct, hOne]
    have square := pow_le_pow_left₀ (show 0 ≤ 1 + 20 * ratio * childRate ^ 2 by positivity) coefficient 2
    have part : 32 * (1 + 20 * ratio * childRate ^ 2) ^ 2 + 2 ≤
        (32 * (161 + 160 * J) ^ 2 + 2) * h ^ 2 := by
      rw [mul_pow] at square
      linarith only [square, hTwo]
    have smallBound : 8 * x * (32 * (1 + 20 * ratio * childRate ^ 2) ^ 2 + 2) ≤
        smallC * gap * plog smallPower gap := by
      calc
        _ ≤ (8 * (2 * gap)) * ((32 * (161 + 160 * J) ^ 2 + 2) * h ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left xGap (by norm_num)) part
            (by positivity) (by linarith only [gapOne])
        _ = _ := by
          dsimp only [smallC, smallPower, h]
          rw [plog_add]
          ring
    refine bound.mono (smallBound.trans ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans gapOne))
      (plog_mono_pow gapOne (le_max_left _ _)) (plog_nonneg gapOne _) (by
        exact mul_nonneg (largeNonnegative.trans (le_max_right _ _)) (zero_le_one.trans gapOne))

#print axioms initialCapped_vertical_jets_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
