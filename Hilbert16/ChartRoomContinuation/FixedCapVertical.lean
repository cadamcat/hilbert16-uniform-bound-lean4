import Hilbert16.FlagPaths.CapBound
import Hilbert16.FlagPaths.CxCapped
import Hilbert16.FlagPaths.CxFree
import Hilbert16.FlagPaths.EntireCap
import Hilbert16.FlagPaths.EntireCapDefs
import Hilbert16.FlagPaths.Pending.CapVerticalConversion
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealCap
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.TowerCompare
import Hilbert16.FlagPaths.VertCalc
/-! # Vertical jets of a cap with fixed tuning -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.FlagPaths
open scoped Topology

/-- At fixed tuning the exponential cap input is eventually much smaller
than the cap value, even after the bounded change of the later logarithm's
real part on the angular slice. Source: `02-flags.tex:470–479,524–533`. -/
theorem fixedCap_eventual_separation {x₀ a τ : ℝ} (hx : 0 < x₀) (hτ : 0 < τ)
    {f : ℝ → ℝ} (clock : ∀ᶠ u in atTop, Real.exp u ≤ f u) (top : Tendsto f atTop atTop) :
    ∀ᶠ u in atTop, 2 ≤ expGap x₀ a u ∧ 2 ≤ f u ∧
      Real.exp (3 / 4 * f u) ≤ τ * Real.exp (f u) ∧
      2 * expGap x₀ a u < τ * Real.exp (f u) * Real.exp (-(1 / 2)) := by
  let factor := 2 * x₀ * Real.exp (-a)
  let c := τ * Real.exp (-(1 / 2))
  have cpos : 0 < c := mul_pos hτ (Real.exp_pos _)
  let K := factor / c + 1
  have Kpos : 0 < K := by
    dsimp [K, factor]
    positivity
  have xin : Tendsto (expGap x₀ a) atTop atTop := by
    have affine : Tendsto (fun u : ℝ => u + -a) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_id
    change Tendsto (fun u : ℝ => x₀ * Real.exp (u - a)) atTop atTop
    simpa only [sub_eq_add_neg, Function.comp_def] using
      (Real.tendsto_exp_atTop.comp affine).const_mul_atTop hx
  filter_upwards [clock, top.eventually_ge_atTop (max 2 (-4 * Real.log τ)),
    xin.eventually_ge_atTop 2, top.eventually (eventually_poly_le_exp K 1)] with u hclock hf hxlarge hK
  have hf₂ := (le_max_left _ _).trans hf
  have ht := (le_max_right _ _).trans hf
  have floor : Real.exp (3 / 4 * f u) ≤ τ * Real.exp (f u) := by
    rw [← Real.exp_log hτ, ← Real.exp_add, Real.exp_le_exp]
    linarith
  refine ⟨hxlarge, hf₂, floor, ?_⟩
  have factorNonneg : 0 ≤ factor := by dsimp [factor]; positivity
  have taken : factor * f u < c * (K * (1 + f u)) := by
    dsimp [K]
    have eq : c * (factor / c + 1) = factor + c := by field_simp
    rw [← mul_assoc, eq]
    nlinarith
  have major : c * (K * (1 + f u)) ≤ c * Real.exp (f u) :=
    mul_le_mul_of_nonneg_left (by simpa only [pow_one] using hK) cpos.le
  calc 2 * expGap x₀ a u = factor * Real.exp u := by
        simp only [expGap, factor, sub_eq_add_neg, Real.exp_add]
        ring
    _ ≤ factor * f u := mul_le_mul_of_nonneg_left hclock factorNonneg
    _ < c * (K * (1 + f u)) := taken
    _ ≤ c * Real.exp (f u) := major
    _ = _ := by dsimp [c]; ring

/-- The actual entire cap has vertical jets measured by its real gap
when the later logarithm's real part stays close. Source:
`02-flags.tex:426–447,524–533`. -/
theorem fixedCap_vertical_jets {N p : ℕ} {U : Set ℝ} (openU : IsOpen U)
    {x₀ a τ u K : ℝ} (hx : 0 < x₀) (hτ : 0 < τ) (hK : 0 ≤ K) {f : ℝ → ℝ}
    (inputLarge : 2 ≤ expGap x₀ a u) (fLarge : 2 ≤ f u)
    (floor : Real.exp (3 / 4 * f u) ≤ τ * Real.exp (f u))
    (separated : 2 * expGap x₀ a u < τ * Real.exp (f u) * Real.exp (-(1 / 2)))
    (g : ℝ → ℂ) (smooth : VSm g U) (jets : VJ N (K * f u * plog p (f u)) g U)
    (close : ∀ v ∈ U, |(g v).re - f u| ≤ 1 / 2) :
    let X := vexp x₀ (u - a)
    let Y := fun v => (τ : ℂ) * Complex.exp (g v)
    let gap := capFun x₀ a τ f u
    VJ N ((4 * capCoreConst N * (1 + 2 * capConst N K p) ^ N) *
        gap * plog (((p + 1) * N) * N) gap)
      (fun v => Y v * (1 - Complex.exp (-(X v / Y v)))) U := by
  intro X Y gg
  let x := expGap x₀ a u
  let y := τ * Real.exp (f u)
  have f₁ : 1 ≤ f u := by linarith
  have xPos : 0 < x := expGap_pos hx a u
  have yPos : 0 < y := mul_pos hτ (Real.exp_pos _)
  have y₂ : 2 ≤ y := by
    have h := Real.add_one_le_exp (3 / 4 * f u)
    linarith
  have logy : 3 / 4 * f u ≤ Real.log y := (Real.le_log_iff_exp_le yPos).mpr floor
  have minGap : min x y ≤ 2 * gg := by
    have h := capFun_lower (x₀ := x₀) (a := a) (τ := τ) (f := f) hx hτ u
    change min x y / 2 ≤ gg at h
    linarith
  have gap₁ : 1 ≤ gg := by linarith [le_min inputLarge y₂]
  let M := K * f u * plog p (f u)
  have Mnonneg : 0 ≤ M := mul_nonneg (mul_nonneg hK (zero_le_one.trans f₁)) (plog_nonneg f₁ p)
  intro w hw r hr₁ hrN
  have xNorm : ‖X w‖ = x := by rw [show X = vexp x₀ (u - a) from rfl, norm_vexp, abs_of_pos hx]; rfl
  have yNorm : ‖Y w‖ = τ * Real.exp ((g w).re) := by
    change ‖(τ : ℂ) * Complex.exp (g w)‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ, Complex.norm_exp]
  have low : y * Real.exp (-(1 / 2)) ≤ ‖Y w‖ := by
    rw [yNorm, show y = τ * Real.exp (f u) from rfl, mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [neg_abs_le ((g w).re - f u), close w hw])) hτ.le
  have up : ‖Y w‖ ≤ y * Real.exp (1 / 2) := by
    rw [yNorm, show y = τ * Real.exp (f u) from rfl, mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [le_abs_self ((g w).re - f u), close w hw])) hτ.le
  have capJets := entireCap_jets openU (c := (τ : ℂ)) (by exact_mod_cast hτ.ne')
    (vexp_smooth x₀ (u - a) U) smooth hw Mnonneg
    (fun s _ => by rw [iteratedDeriv_vexp, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul])
    (fun s h₁ h₂ => jets w hw s h₁ h₂)
    (fun contrary => (not_lt_of_ge contrary (by rw [xNorm]; exact separated.trans_le low)).elim)
    r hr₁ hrN
  change _ ≤ capCoreConst N * min ‖X w‖ ‖Y w‖ *
    (1 + min 1 (‖X w‖ / ‖Y w‖) * capLambda N M) ^ r at capJets
  rw [xNorm] at capJets
  have convert := cap_vertical_conversion (η := ‖Y w‖) (g := gg)
    (K := capCoreConst N) (Λ := capLambda N M) (p := plog ((p + 1) * N) gg)
    xPos yPos low up (capCoreConst_nonneg N) (zero_le_one.trans (capLambda_one_le N Mnonneg))
    (capConst_nonneg N hK p) minGap (one_le_plog gap₁ _)
    (by simpa only [capLambda, M] using (cap_min_bound (S := N) (P := p)
      (one_le_two.trans inputLarge) y₂ f₁ hK logy gap₁ minGap)) hrN
  exact capJets.trans (convert.trans (le_of_eq (by rw [plog_mul ((p + 1) * N) N])))

#print axioms fixedCap_eventual_separation
#print axioms fixedCap_vertical_jets

end Hilbert16.FramePolynomial.ChartRoomAssembly
