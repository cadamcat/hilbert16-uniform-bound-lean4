import Hilbert16.FlagPaths.AffineSum
import Hilbert16.FlagPaths.CxAffine
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.VertCalc
/-! # Vertical jets of a positive affine exponential row -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.FlagPaths

/-- The later vertical logarithm jets and their real parts control an affine
exponential row. A real lower bound by a fixed fraction of the leading
scale measures those jets in the row's own reference.
Source: `02-flags.tex:338–364,366–387,409–424`. -/
theorem initialVerticalAffine_jets
    {m N p : ℕ} {U : Set ℝ} (openU : IsOpen U)
    (c : Fin m → ℝ) (lead : Fin m) (before : ∀ l, l < lead → c l = 0)
    (f : Fin m → ℝ) (L : Fin m → ℝ → ℂ) (β : ℝ → ℂ) {K M reference fraction : ℝ}
    (cap : 0 ≤ K) (backgroundCap : 0 ≤ M) (fractionPositive : 0 < fraction) (fractionLe : fraction ≤ 1)
    (leadingBound : fraction * Real.exp (f lead) ≤ reference) (referenceFloor : 1 / fraction ≤ reference)
    (one : ∀ l, lead ≤ l → 1 ≤ f l) (ordered : ∀ l, lead ≤ l → f l ≤ f lead)
    (smooth : ∀ l, VSm (L l) U) (backgroundSmooth : VSm β U)
    (jets : ∀ l, lead ≤ l → VJ N (K * f l * plog p (f l)) (L l) U)
    (reBound : ∀ l, lead ≤ l → ∀ w ∈ U, (L l w).re ≤ f l + 1)
    (background : VJ N M β U) :
    let expCap := Real.exp 1 * ((N.factorial : ℝ) * 4 ^ N * (1 + K) ^ N)
    let power := (p + 1) * N
    VJ N ((coeffMass c * expCap + M) * (2 ^ power / fraction) * reference * plog power reference)
      (fun w => ∑ l, (c l : ℂ) * Complex.exp (L l w) + β w) U := by
  let expCap := Real.exp 1 * ((N.factorial : ℝ) * 4 ^ N * (1 + K) ^ N)
  let power := (p + 1) * N
  let Z := Real.exp (f lead)
  have expCapNonnegative : 0 ≤ expCap := by dsimp [expCap]; positivity
  have ZOne : 1 ≤ Z := Real.one_le_exp (zero_le_one.trans (one lead le_rfl))
  have term (l : Fin m) :
      VJ N (|c l| * (expCap * Z * plog power Z)) (fun w => (c l : ℂ) * Complex.exp (L l w)) U := by
    by_cases zero : c l = 0
    · have eq : EqOn (fun w => (c l : ℂ) * Complex.exp (L l w)) (fun _ => 0) U := by
        intro w _
        simp [zero]
      simpa only [zero, abs_zero, zero_mul] using (VJ.zero (S := N) U).congr openU eq
    · have later : lead ≤ l := le_of_not_gt fun lt => zero (before l lt)
      have bound := vexp_term openU cap (one l later) (jets l later) (smooth l) (reBound l later)
      refine (bound.const_mul openU (smooth l).cexp (c l : ℂ)).mono ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have expBound := Real.exp_le_exp.mpr (ordered l later)
      have expOne := Real.one_le_exp (zero_le_one.trans (one l later))
      exact mul_le_mul (mul_le_mul_of_nonneg_left expBound expCapNonnegative)
        (plog_mono expOne expBound power) (plog_nonneg expOne _) (by positivity)
  have smoothTerm (l : Fin m) : VSm (fun w => (c l : ℂ) * Complex.exp (L l w)) U :=
    (smooth l).cexp.const_mul (c l : ℂ)
  have series := VJ.sum (S := N) Finset.univ openU (fun l _ => term l) smoothTerm
  have sum := series.add openU background (VSm.sum _ smoothTerm) backgroundSmooth
  have scaleCapNonnegative : 0 ≤ coeffMass c * expCap + M :=
    add_nonneg (mul_nonneg (coeffMass_nonneg c) expCapNonnegative) backgroundCap
  have productOne : 1 ≤ Z * plog power Z :=
    (one_le_plog ZOne power).trans (le_mul_of_one_le_left (plog_nonneg ZOne power) ZOne)
  have scale := plog_scale (P := power) fractionPositive fractionLe leadingBound ZOne referenceFloor
  refine sum.mono ?_
  rw [← Finset.sum_mul, show ∑ l, |c l| = coeffMass c from rfl]
  calc
    _ ≤ (coeffMass c * expCap + M) * (Z * plog power Z) := by
      have pay := mul_le_mul_of_nonneg_left productOne backgroundCap
      linarith only [pay]
    _ ≤ (coeffMass c * expCap + M) * (2 ^ power / fraction * (reference * plog power reference)) :=
      mul_le_mul_of_nonneg_left scale scaleCapNonnegative
    _ = _ := by ring

#print axioms initialVerticalAffine_jets

end Hilbert16.FramePolynomial.ChartRoomAssembly
