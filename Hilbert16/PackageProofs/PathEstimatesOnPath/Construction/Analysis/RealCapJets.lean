import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.CapBound
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.EntireCap
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.EntireCapDefs
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCap
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealClasses
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.VertCalc
/-!
# Polylogarithmic jets of the entire cap on the real line

The jets of the cap are bounded by `min (x, y)` times powers of
`1 + min (1, x/y) Λ` (`entireCap_jets`); the logarithmic absorption bound
turns this into `g · polylog g`. Source: 02-flags.tex:426–447.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Set Filter
open scoped Topology

/-- The jet constant of the entire cap. -/
def capJetConst (S : ℕ) (C : ℝ) (P : ℕ) : ℝ := 2 * capCoreConst S * (1 + capConst S C P) ^ S

theorem capJetConst_nonneg (S : ℕ) {C : ℝ} (hC : 0 ≤ C) (P : ℕ) : 0 ≤ capJetConst S C P := by
  unfold capJetConst
  have := capCoreConst_nonneg S
  have := capConst_nonneg S hC P
  positivity

variable {x₀ a τ : ℝ} {f : ℝ → ℝ}

/-- Polylogarithmic jet bound of the cap, when the cap value is at least
`e^(3f/4)` and the exponential gap is at least `2`. -/
theorem JetsAt.cap (hx : 0 < x₀) (hτ : 0 < τ) (hf : Smooth f) {S : ℕ} {u C : ℝ} {P : ℕ}
    (hfj : JetsAt S C P f u) (hC : 0 ≤ C) (hf1 : 1 ≤ f u) (hx2 : 2 ≤ expGap x₀ a u)
    (hfloor : Real.exp (-(f u) / 4) ≤ τ) :
    JetsAt S (capJetConst S C P) ((P + 1) * S * S) (capFun x₀ a τ f) u := by
  intro r hr1 hrS
  set x := expGap x₀ a u with hx_def
  set y := τ * Real.exp (f u) with hy_def
  set g := capFun x₀ a τ f u with hg_def
  have hx' : 0 < x := expGap_pos hx a u
  have hy' : 0 < y := capValue_pos hτ u
  -- the cap value is at least `e^(3f/4)`
  have hy34 : Real.exp (3 / 4 * f u) ≤ y := by
    have : Real.exp (3 / 4 * f u) = Real.exp (-(f u) / 4) * Real.exp (f u) := by
      rw [← Real.exp_add]; ring_nf
    rw [this, hy_def]
    exact mul_le_mul_of_nonneg_right hfloor (Real.exp_pos _).le
  have hy2 : 2 ≤ y := by
    refine three_quarters_exp_ge_two.trans (le_trans ?_ hy34)
    exact Real.exp_le_exp.2 (by linarith)
  have hlogy : 3 / 4 * f u ≤ Real.log y := by
    rw [← Real.log_exp (3 / 4 * f u)]; exact Real.log_le_log (Real.exp_pos _) hy34
  have hg_low := capFun_lower (a := a) (f := f) hx hτ u
  have hmin2 : 2 ≤ min x y := le_min hx2 hy2
  have hg1 : 1 ≤ g := by rw [hg_def]; linarith
  have hgxy : min x y ≤ 2 * g := by rw [hg_def]; linarith
  -- the complex form of the cap
  set X : ℝ → ℂ := fun t => ((expGap x₀ a t : ℝ) : ℂ) with hX_def
  set G : ℝ → ℂ := fun t => ((f t : ℝ) : ℂ) with hG_def
  have hfun : (fun t => ((capFun x₀ a τ f t : ℝ) : ℂ)) = fun v => (τ : ℂ) * Complex.exp (G v) *
      (1 - Complex.exp (-(X v / ((τ : ℂ) * Complex.exp (G v))))) := by
    funext t; simp only [capFun, X, G]; push_cast; rfl
  set M := C * f u * plog P (f u) with hM_def
  have hM0 : 0 ≤ M := by have := plog_nonneg hf1 P; positivity
  have hXs : VSm X univ := fun n =>
    (Complex.ofRealCLM.contDiff.comp (expGap_smooth x₀ a n)).contDiffOn
  have hGs : VSm G univ := fun n => (Complex.ofRealCLM.contDiff.comp (hf n)).contDiffOn
  have hXn : ‖X u‖ = x := by
    show ‖((expGap x₀ a u : ℝ) : ℂ)‖ = x
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx']
  have hYn : ‖(τ : ℂ) * Complex.exp (G u)‖ = y := by
    simp only [G]
    rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hy']
  have hXd : ∀ t, t ≤ S → ‖iteratedDeriv t X u‖ ≤ ‖X u‖ := by
    intro t _
    rw [norm_iteratedDeriv_ofReal (expGap_smooth x₀ a), iteratedDeriv_expGap, hXn,
      abs_of_pos hx']
  have hGd : ∀ t, 1 ≤ t → t ≤ S → ‖iteratedDeriv t G u‖ ≤ M := by
    intro t ht1 htS
    rw [norm_iteratedDeriv_ofReal hf]
    exact hfj t ht1 htS
  have hζ : X u / ((τ : ℂ) * Complex.exp (G u)) = ((x / y : ℝ) : ℂ) := by
    simp only [X, G, hx_def, hy_def]; push_cast; rfl
  have hsector : ‖(τ : ℂ) * Complex.exp (G u)‖ ≤ 2 * ‖X u‖ →
      ‖X u / ((τ : ℂ) * Complex.exp (G u))‖ / 2 ≤ (X u / ((τ : ℂ) * Complex.exp (G u))).re := by
    intro _
    rw [hζ, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re,
      abs_of_pos (div_pos hx' hy')]
    have := div_pos hx' hy'
    linarith
  have hcore := entireCap_jets isOpen_univ (c := (τ : ℂ)) (by exact_mod_cast hτ.ne') hXs hGs
    (mem_univ u) hM0 hXd hGd hsector r hr1 hrS
  rw [← hfun, norm_iteratedDeriv_ofReal (capFun_smooth hx hτ hf), hXn, hYn] at hcore
  -- absorption
  set N := (P + 1) * S with hN
  set K₁ := capConst S C P with hK₁
  have hK₁0 : 0 ≤ K₁ := capConst_nonneg S hC P
  have hcm : min 1 (x / y) * capLambda S M ≤ K₁ * plog N g := by
    have := cap_min_bound (S := S) (P := P) (C := C) (by linarith : (1 : ℝ) ≤ x) hy2 hf1 hC hlogy
      hg1 hgxy
    simpa [capLambda, hM_def] using this
  have hpl := one_le_plog hg1 N
  have hbase : 1 + min 1 (x / y) * capLambda S M ≤ (1 + K₁) * plog N g := by nlinarith
  have hb0 : 0 ≤ 1 + min 1 (x / y) * capLambda S M := by
    have := capLambda_one_le S hM0
    have : 0 ≤ min 1 (x / y) := le_min zero_le_one (div_pos hx' hy').le
    positivity
  have hpow : (1 + min 1 (x / y) * capLambda S M) ^ r ≤ (1 + K₁) ^ S * plog (N * S) g := by
    refine (pow_le_pow_left₀ hb0 hbase r).trans ?_
    rw [mul_pow, plog_mul N S]
    refine mul_le_mul (pow_le_pow_right₀ (by linarith) hrS) (pow_le_pow_right₀ hpl hrS)
      (pow_nonneg (by linarith) _) (by positivity)
  have hK := capCoreConst_nonneg S
  have hmin0 : 0 ≤ min x y := le_min hx'.le hy'.le
  refine hcore.trans ?_
  calc capCoreConst S * min x y * (1 + min 1 (x / y) * capLambda S M) ^ r
      ≤ capCoreConst S * (2 * g) * ((1 + K₁) ^ S * plog (N * S) g) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hgxy hK) hpow (by positivity) (by positivity)
    _ = capJetConst S C P * g * plog ((P + 1) * S * S) g := by
        simp only [capJetConst, hN, hK₁]; ring

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
