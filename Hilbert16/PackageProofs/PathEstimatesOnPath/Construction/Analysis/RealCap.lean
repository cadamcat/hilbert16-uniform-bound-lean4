import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealClasses
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Separation.FreeGapPaths
/-!
# The entire cap on the real line

The cap of an exponential gap `x = x₀ e^(t-a)` by a cap value `y = τ e^f` is
`g = y (1 - e^(-x/y))`. It is positive, at most `min (x, y)` and at least the
parallel sum `x y / (x + y)`, hence at least `min (x, y) / 2`; its logarithmic
derivative `ρ + (1 - ρ) f'` with `ρ = (x/y) / (e^(x/y) - 1) ∈ (0, 1]` lies
between `1` and `f'` when `f' ≥ 1`. Source: 02-flags.tex:309–314,426–447.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Set Filter
open scoped Topology

/-- The entire cap of an exponential gap by a cap value. -/
def capFun (x₀ a τ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  τ * Real.exp (f t) * (1 - Real.exp (-(expGap x₀ a t / (τ * Real.exp (f t)))))

variable {x₀ a τ : ℝ} {f : ℝ → ℝ}

theorem capValue_pos (hτ : 0 < τ) (t : ℝ) : 0 < τ * Real.exp (f t) := mul_pos hτ (Real.exp_pos _)

theorem one_sub_exp_neg_pos {r : ℝ} (hr : 0 < r) : 0 < 1 - Real.exp (-r) := by
  have : Real.exp (-r) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  linarith

theorem one_sub_exp_neg_le (r : ℝ) : 1 - Real.exp (-r) ≤ r := by
  have := Real.add_one_le_exp (-r); linarith

theorem one_sub_exp_neg_le_one (r : ℝ) : 1 - Real.exp (-r) ≤ 1 := by
  have := Real.exp_pos (-r); linarith

theorem div_one_add_le_one_sub_exp_neg {r : ℝ} (hr : 0 ≤ r) : r / (1 + r) ≤ 1 - Real.exp (-r) := by
  have h1 : 1 + r ≤ Real.exp r := by have := Real.add_one_le_exp r; linarith
  have h2 : Real.exp (-r) * Real.exp r = 1 := by rw [← Real.exp_add]; simp
  have h3 : 0 < 1 + r := by linarith
  rw [div_le_iff₀ h3]
  have := Real.exp_pos (-r)
  nlinarith

theorem capFun_eq (t : ℝ) : capFun x₀ a τ f t =
    τ * Real.exp (f t) * (1 - Real.exp (-(expGap x₀ a t / (τ * Real.exp (f t))))) := rfl

theorem capFun_pos (hx : 0 < x₀) (hτ : 0 < τ) (t : ℝ) : 0 < capFun x₀ a τ f t := by
  unfold capFun
  have hy := capValue_pos (f := f) hτ t
  exact mul_pos hy (one_sub_exp_neg_pos (div_pos (expGap_pos hx a t) hy))

theorem capFun_smooth (hx : 0 < x₀) (hτ : 0 < τ) (hf : Smooth f) : Smooth (capFun x₀ a τ f) := by
  intro n
  have hg : ContDiff ℝ n (fun t => τ * Real.exp (f t)) := contDiff_const.mul (hf.exp n)
  have hr : ContDiff ℝ n (fun t => expGap x₀ a t / (τ * Real.exp (f t))) :=
    (expGap_smooth x₀ a n).div hg (fun t => (capValue_pos hτ t).ne')
  exact hg.mul (contDiff_const.sub hr.neg.exp)

theorem capFun_le_left (hx : 0 < x₀) (hτ : 0 < τ) (t : ℝ) :
    capFun x₀ a τ f t ≤ expGap x₀ a t := by
  unfold capFun
  have hy := capValue_pos (f := f) hτ t
  calc τ * Real.exp (f t) * (1 - Real.exp (-(expGap x₀ a t / (τ * Real.exp (f t)))))
      ≤ τ * Real.exp (f t) * (expGap x₀ a t / (τ * Real.exp (f t))) :=
        mul_le_mul_of_nonneg_left (one_sub_exp_neg_le _) hy.le
    _ = expGap x₀ a t := by field_simp

theorem capFun_le_right (hx : 0 < x₀) (hτ : 0 < τ) (t : ℝ) :
    capFun x₀ a τ f t ≤ τ * Real.exp (f t) := by
  unfold capFun
  have hy := capValue_pos (f := f) hτ t
  calc τ * Real.exp (f t) * (1 - Real.exp (-(expGap x₀ a t / (τ * Real.exp (f t)))))
      ≤ τ * Real.exp (f t) * 1 := mul_le_mul_of_nonneg_left (one_sub_exp_neg_le_one _) hy.le
    _ = τ * Real.exp (f t) := mul_one _

/-- The entire cap dominates the parallel sum. -/
theorem parallel_le_capFun (hx : 0 < x₀) (hτ : 0 < τ) (t : ℝ) :
    expGap x₀ a t * (τ * Real.exp (f t)) / (expGap x₀ a t + τ * Real.exp (f t)) ≤
      capFun x₀ a τ f t := by
  unfold capFun
  set x := expGap x₀ a t
  set y := τ * Real.exp (f t)
  have hx' : 0 < x := expGap_pos hx a t
  have hy' : 0 < y := capValue_pos hτ t
  have hr : 0 ≤ x / y := (div_pos hx' hy').le
  have h1 := div_one_add_le_one_sub_exp_neg hr
  have e : x * y / (x + y) = y * (x / y / (1 + x / y)) := by
    field_simp
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h1 hy'.le

theorem capFun_lower (hx : 0 < x₀) (hτ : 0 < τ) (t : ℝ) :
    min (expGap x₀ a t) (τ * Real.exp (f t)) / 2 ≤ capFun x₀ a τ f t := by
  refine le_trans ?_ (parallel_le_capFun hx hτ t)
  set x := expGap x₀ a t
  set y := τ * Real.exp (f t)
  have hx' : 0 < x := expGap_pos hx a t
  have hy' : 0 < y := capValue_pos hτ t
  rw [le_div_iff₀ (by positivity)]
  rcases le_total x y with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith

/-- Derivative of the entire cap: `f' g + y e^(-r) r (1 - f')` with `r = x / y`. -/
theorem hasDerivAt_capFun (hx : 0 < x₀) (hτ : 0 < τ) (hf : Smooth f) (u : ℝ) :
    HasDerivAt (capFun x₀ a τ f)
      (deriv f u * capFun x₀ a τ f u +
        τ * Real.exp (f u) * Real.exp (-(expGap x₀ a u / (τ * Real.exp (f u)))) *
          (expGap x₀ a u / (τ * Real.exp (f u))) * (1 - deriv f u)) u := by
  have hfd : HasDerivAt f (deriv f u) u :=
    ((hf 1).differentiable (by norm_num) u).hasDerivAt
  have hX : HasDerivAt (expGap x₀ a) (expGap x₀ a u) u := by
    have := ((expGap_smooth x₀ a) 1).differentiable (by norm_num) u
    have h := this.hasDerivAt
    rwa [deriv_expGap] at h
  have hY : HasDerivAt (fun t => τ * Real.exp (f t)) (τ * (Real.exp (f u) * deriv f u)) u :=
    (hfd.exp).const_mul τ
  have hYne : τ * Real.exp (f u) ≠ 0 := (capValue_pos hτ u).ne'
  have hR := hX.div hY hYne
  have hE := (hR.neg).exp
  have hG := hY.mul ((hasDerivAt_const u (1 : ℝ)).sub hE)
  have hcap : capFun x₀ a τ f = fun t => τ * Real.exp (f t) *
      (1 - Real.exp (-(expGap x₀ a t / (τ * Real.exp (f t))))) := rfl
  rw [hcap]
  convert hG using 1
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.div_apply]
  field_simp
  ring

theorem deriv_capFun (hx : 0 < x₀) (hτ : 0 < τ) (hf : Smooth f) (u : ℝ) :
    deriv (capFun x₀ a τ f) u =
      deriv f u * capFun x₀ a τ f u +
        τ * Real.exp (f u) * Real.exp (-(expGap x₀ a u / (τ * Real.exp (f u)))) *
          (expGap x₀ a u / (τ * Real.exp (f u))) * (1 - deriv f u) :=
  (hasDerivAt_capFun hx hτ hf u).deriv

/-- When the controlling rate is at least one, the cap's logarithmic derivative
lies between `1` and that rate. -/
theorem capFun_deriv_bounds (hx : 0 < x₀) (hτ : 0 < τ) (hf : Smooth f) {u : ℝ}
    (hf' : 1 ≤ deriv f u) :
    capFun x₀ a τ f u ≤ deriv (capFun x₀ a τ f) u ∧
      deriv (capFun x₀ a τ f) u ≤ capFun x₀ a τ f u * deriv f u := by
  rw [deriv_capFun hx hτ hf]
  set y := τ * Real.exp (f u) with hy_def
  set r := expGap x₀ a u / y with hr_def
  set E := Real.exp (-r) with hE_def
  have hy : 0 < y := capValue_pos hτ u
  have hr : 0 < r := div_pos (expGap_pos hx a u) hy
  have hE : 0 < E := Real.exp_pos _
  have hg : capFun x₀ a τ f u = y * (1 - E) := rfl
  rw [hg]
  have hEr : E * Real.exp r = 1 := by rw [hE_def, ← Real.exp_add]; simp
  have h1 : 1 + r ≤ Real.exp r := by have := Real.add_one_le_exp r; linarith
  have hkey : y * E * r ≤ y * (1 - E) := by
    have : E * (1 + r) ≤ 1 := by nlinarith
    have : E * r ≤ 1 - E := by nlinarith
    nlinarith
  have hT : 0 ≤ y * E * r := by positivity
  constructor
  · nlinarith
  · nlinarith

theorem inv_expGap_eq (_hx : 0 < x₀) (t : ℝ) :
    (expGap x₀ a t)⁻¹ = x₀⁻¹ * Real.exp (a - t) := by
  unfold expGap
  rw [mul_inv, ← Real.exp_neg]; ring_nf

theorem iteratedDeriv_inv_expGap (hx : 0 < x₀) (r : ℕ) :
    iteratedDeriv r (fun t => (expGap x₀ a t)⁻¹) = fun t => (-1) ^ r * (expGap x₀ a t)⁻¹ := by
  have hfun : (fun t => (expGap x₀ a t)⁻¹) = fun t => x₀⁻¹ * Real.exp (a - t) := by
    funext t; exact inv_expGap_eq hx t
  rw [hfun]
  have hd : ∀ c : ℝ, deriv (fun t => c * Real.exp (a - t)) = fun t => -(c * Real.exp (a - t)) := by
    intro c
    funext t
    have h1 : HasDerivAt (fun t : ℝ => a - t) (-1) t := by
      have := (hasDerivAt_id t).const_sub a
      simpa using this
    have := (h1.exp).const_mul c
    rw [this.deriv]; ring
  induction r with
  | zero => funext t; simp [inv_expGap_eq hx t]
  | succ r ih =>
    rw [iteratedDeriv_succ, ih]
    have : (fun t => (-1 : ℝ) ^ r * (expGap x₀ a t)⁻¹) =
        fun t => ((-1) ^ r * x₀⁻¹) * Real.exp (a - t) := by
      funext t; rw [inv_expGap_eq hx t]; ring
    rw [this, hd]
    funext t
    rw [inv_expGap_eq hx t]; ring

theorem abs_iteratedDeriv_inv_expGap (hx : 0 < x₀) (r : ℕ) (u : ℝ) :
    |iteratedDeriv r (fun t => (expGap x₀ a t)⁻¹) u| = (expGap x₀ a u)⁻¹ := by
  rw [iteratedDeriv_inv_expGap hx, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (inv_pos.2 (expGap_pos hx a u))]

theorem abs_iteratedDeriv_inv_capValue (hτ : 0 < τ) (hf : Smooth f) (r : ℕ) (u : ℝ) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ t, 1 ≤ t → t ≤ r → |iteratedDeriv t f u| ≤ M) :
    |iteratedDeriv r (fun t => (τ * Real.exp (f t))⁻¹) u| ≤
      (τ * Real.exp (f u))⁻¹ * ((r.factorial : ℝ) * 4 ^ r * (1 + M) ^ r) := by
  have hfun : (fun t => (τ * Real.exp (f t))⁻¹) = fun t => Real.exp (-f t - Real.log τ) := by
    funext t
    rw [Real.exp_sub, Real.exp_neg, Real.exp_log hτ]; field_simp
  have hs : Smooth (fun t => -f t - Real.log τ) := fun n => (hf n).neg.sub contDiff_const
  have hder : ∀ t, 1 ≤ t → iteratedDeriv t (fun s => -f s - Real.log τ) u = -iteratedDeriv t f u := by
    intro t ht
    have h1 : (fun s => -f s - Real.log τ) = fun s => -Real.log τ + -f s := by
      funext s; ring
    rw [h1, iteratedDeriv_const_add ht, iteratedDeriv_fun_neg]
  have hb := abs_iteratedDeriv_exp_le hs r u hM0 (fun t ht1 htr => by
    rw [hder t ht1, abs_neg]; exact hM t ht1 htr)
  rw [hfun]
  calc _ ≤ _ := hb
    _ = _ := by rw [show Real.exp (-f u - Real.log τ) = (τ * Real.exp (f u))⁻¹ from
          (congrFun hfun u).symm]


theorem one_add_log_le_two_mul {z g : ℝ} (hz : 0 < z) (hg : 1 ≤ g) (hzg : z ≤ 2 * g) :
    1 + Real.log z ≤ 2 * (1 + Real.log g) := by
  have h1 : Real.log z ≤ Real.log (2 * g) := Real.log_le_log hz hzg
  rw [Real.log_mul (by norm_num) (by linarith)] at h1
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h3 := Real.log_nonneg hg
  linarith

theorem three_quarters_exp_ge_two : (2 : ℝ) ≤ Real.exp (3 / 4) := by
  have := Real.quadratic_le_exp_of_nonneg (x := 3 / 4) (by norm_num); norm_num at this; linarith

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
