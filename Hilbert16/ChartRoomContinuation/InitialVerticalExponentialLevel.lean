import Hilbert16.FlagPaths.CxDerived
import Hilbert16.FlagPaths.CxTower
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.TowerCompare
import Hilbert16.FlagPaths.VertCalc
/-! # The first exponential level with polynomial vertical jet bounds -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.FlagPaths

/-- Polynomial jets of the input become polylogarithmic jets relative to
the first exponential level. An angular range short on the scale of that
level bounds its norm uniformly in the same reference.
Source: `02-flags.tex:366–424,449–465`. -/
theorem initialVerticalExponentialLevel_exists {K W : ℝ} (cap : 0 ≤ K) (width : 0 ≤ W)
    (N p : ℕ) (order : 1 ≤ N) :
    ∃ (C floor : ℝ), 0 ≤ C ∧
      ∀ {ρ f : ℝ} {g : ℝ → ℂ},
        (0 : ℝ) ∈ Ioo (-ρ) ρ → floor ≤ f → g 0 = (f : ℂ) →
        VSm g (Ioo (-ρ) ρ) → VJ N (K * f ^ p) g (Ioo (-ρ) ρ) →
        (∀ w ∈ Ioo (-ρ) ρ, |w| * Real.exp f ≤ W) →
        VJ N (C * Real.exp f * plog (p * N) (Real.exp f)) (fun w => Complex.exp (g w)) (Ioo (-ρ) ρ) ∧
        ∀ w ∈ Ioo (-ρ) ρ, ‖Complex.exp (g w)‖ ≤ Real.exp 1 * Real.exp f := by
  obtain ⟨floor, late⟩ := eventually_atTop.mp (Hilbert16.FlagPaths.eventually_poly_le_exp (W * K) p)
  let C := Real.exp 1 * ((N.factorial : ℝ) * 4 ^ N * (1 + K) ^ N)
  refine ⟨C, max 1 floor, by dsimp [C]; positivity, ?_⟩
  intro ρ f g zero big atZero smooth jets angular
  let M := K * f ^ p
  have one : 1 ≤ f := (le_max_left _ _).trans big
  have nonnegative : 0 ≤ M := mul_nonneg cap (pow_nonneg (zero_le_one.trans one) _)
  have short : W * M ≤ Real.exp f := by
    calc
      _ = W * K * f ^ p := by dsimp [M]; ring
      _ ≤ W * K * (1 + f) ^ p := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans one) (by linarith only) p) (mul_nonneg width cap)
      _ ≤ _ := late f ((le_max_right _ _).trans big)
  have reBound (w : ℝ) (hw : w ∈ Ioo (-ρ) ρ) : (g w).re ≤ f + 1 := by
    have slope := mvt_first order smooth jets hw zero
    rw [atZero] at slope
    have re : (g w).re - f ≤ ‖g w - (f : ℂ)‖ := by
      simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.re_le_norm (g w - (f : ℂ))
    have step := mul_le_mul_of_nonneg_left (angular w hw) nonnegative
    have useful : (M * |w|) * Real.exp f ≤ 1 * Real.exp f := by
      rw [mul_assoc, one_mul]
      exact step.trans (by simpa only [mul_comm M W] using short)
    have unit := le_of_mul_le_mul_right useful (Real.exp_pos f)
    linarith only [re, slope, unit]
  have estimate := jets.cexp isOpen_Ioo smooth nonnegative reBound
  refine ⟨estimate.mono ?_, ?_⟩
  · have first : 1 + M ≤ (1 + K) * (1 + f) ^ p := by
      rw [add_mul, one_mul]
      have baseOne : 1 ≤ 1 + f := le_add_of_nonneg_right (zero_le_one.trans one)
      have enlarges : f ≤ 1 + f := le_add_of_nonneg_left zero_le_one
      exact add_le_add (one_le_pow₀ baseOne)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans one) enlarges p) cap)
    have bound := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + M) first N
    calc
      _ ≤ Real.exp (f + 1) * ((N.factorial : ℝ) * 4 ^ N * ((1 + K) * (1 + f) ^ p) ^ N) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound (by positivity)) (Real.exp_pos _).le
      _ = _ := by rw [Real.exp_add, mul_pow, ← pow_mul, plog, Real.log_exp]; dsimp only [C]; ring
  · intro w hw
    rw [Complex.norm_exp, ← Real.exp_add, add_comm 1]
    exact Real.exp_le_exp.mpr (reBound w hw)

#print axioms initialVerticalExponentialLevel_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
