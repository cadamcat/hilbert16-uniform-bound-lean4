import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.ImplicitRoots.StripTanh
/-!
# The tanh interpolation basis

Centered value bumps `1 - tanh² (c₀ w)` and basis functions
`(1 - tanh² (c₀ w)) tanh (c w)^a` are holomorphic and bounded on horizontal
strips with fixed room. Cauchy's estimate bounds all their derivatives,
uniformly in the bump scale `c₀ ≤ c`; positive derivatives of the bump carry a
factor `c₀`.
-/

noncomputable section

namespace Hilbert16.ImplicitRoots

open Complex Set Filter Metric
open scoped Topology Real Nat

/-- The centered value bump. -/
def bumpC (c₀ : ℝ) (w : ℂ) : ℂ := 1 - tanh ((c₀ : ℂ) * w) ^ 2

/-- The centered basis functions. -/
def basisC (c c₀ : ℝ) (a : ℕ) (w : ℂ) : ℂ := bumpC c₀ w * tanh ((c : ℂ) * w) ^ a

/-- The real centered value bump. -/
def bumpR (c₀ : ℝ) (t : ℝ) : ℝ := 1 - Real.tanh (c₀ * t) ^ 2

/-- The real centered basis functions. -/
def basisR (c c₀ : ℝ) (a : ℕ) (t : ℝ) : ℝ := bumpR c₀ t * Real.tanh (c * t) ^ a

theorem bumpC_ofReal (c₀ t : ℝ) : bumpC c₀ (t : ℂ) = (bumpR c₀ t : ℂ) := by
  simp only [bumpC, bumpR]; push_cast; ring

theorem basisC_ofReal (c c₀ : ℝ) (a : ℕ) (t : ℝ) :
    basisC c c₀ a (t : ℂ) = (basisR c c₀ a t : ℂ) := by
  simp only [basisC, basisR, bumpC_ofReal]; push_cast; ring

/-- The open strip on which `tanh (s ·)` is holomorphic. -/
def poleFree (s : ℝ) : Set ℂ := {w | s * |w.im| < π / 2}

theorem poleFree_open (s : ℝ) : IsOpen (poleFree s) :=
  isOpen_lt (continuous_const.mul (continuous_abs.comp Complex.continuous_im)) continuous_const

theorem im_mul_ofReal (s : ℝ) (w : ℂ) : ((s : ℂ) * w).im = s * w.im := by simp

theorem analyticAt_tanh_mul {s : ℝ} (hs : 0 ≤ s) {w : ℂ} (hw : w ∈ poleFree s) :
    AnalyticAt ℂ (fun w => tanh ((s : ℂ) * w)) w := by
  have h : |((s : ℂ) * w).im| < π / 2 := by
    rw [im_mul_ofReal, abs_mul, abs_of_nonneg hs]; exact hw
  exact (analyticAt_tanh h).comp (analyticAt_const.mul analyticAt_id)

theorem poleFree_anti {s s' : ℝ} (hs : 0 ≤ s) (h : s ≤ s') : poleFree s' ⊆ poleFree s :=
  fun w hw => lt_of_le_of_lt (mul_le_mul_of_nonneg_right h (abs_nonneg _)) hw

theorem bumpC_analyticOnNhd {c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    AnalyticOnNhd ℂ (bumpC c₀) (poleFree c₀) := fun w hw =>
  analyticAt_const.sub ((analyticAt_tanh_mul hc₀ hw).pow 2)

theorem basisC_analyticOnNhd {c c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c) (a : ℕ) :
    AnalyticOnNhd ℂ (basisC c c₀ a) (poleFree c) := fun w hw =>
  (bumpC_analyticOnNhd hc₀ w (poleFree_anti hc₀ hc hw)).mul
    ((analyticAt_tanh_mul (hc₀.trans hc) hw).pow a)

theorem norm_bumpC_le {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {w : ℂ} (hw : c₀ * |w.im| ≤ π / 4) :
    ‖bumpC c₀ w‖ ≤ 2 := by
  apply norm_one_sub_tanh_sq_le_two
  rw [im_mul_ofReal, abs_mul, abs_of_nonneg hc₀]; exact hw

theorem norm_basisC_le {c c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c) (a : ℕ) {w : ℂ}
    (hw : c * |w.im| ≤ π / 4) : ‖basisC c c₀ a w‖ ≤ 2 := by
  have h1 : c₀ * |w.im| ≤ π / 4 :=
    le_trans (mul_le_mul_of_nonneg_right hc (abs_nonneg _)) hw
  have h2 : ‖tanh ((c : ℂ) * w)‖ ≤ 1 := by
    apply norm_tanh_le_one
    rw [im_mul_ofReal, abs_mul, abs_of_nonneg (hc₀.trans hc)]; exact hw
  rw [basisC, norm_mul, norm_pow]
  calc ‖bumpC c₀ w‖ * ‖tanh ((c : ℂ) * w)‖ ^ a ≤ 2 * 1 ^ a :=
        mul_le_mul (norm_bumpC_le hc₀ h1) (pow_le_pow_left₀ (norm_nonneg _) h2 a)
          (by positivity) (by norm_num)
    _ = 2 := by simp

theorem abs_im_le_of_mem_closedBall {z w : ℂ} {R : ℝ} (hw : w ∈ closedBall z R) :
    |w.im| ≤ |z.im| + R := by
  have h1 : |w.im - z.im| ≤ ‖w - z‖ := by
    rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
  rw [mem_closedBall, dist_eq_norm] at hw
  have := abs_sub_abs_le_abs_sub w.im z.im
  linarith

/-- Derivatives of the basis functions on the strip `|Im| < W`, from Cauchy's estimate on
discs of radius `W`. -/
theorem norm_iteratedDeriv_basisC_le {c c₀ W : ℝ} (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c) (hW : 0 < W)
    (hcW : c * W ≤ π / 8) (a k : ℕ) {w : ℂ} (hw : |w.im| < W) :
    ‖iteratedDeriv k (basisC c c₀ a) w‖ ≤ k ! * 2 / W ^ k := by
  have hc0 : 0 ≤ c := hc₀.trans hc
  refine norm_iteratedDeriv_le_of_closedBall (poleFree_open c) (basisC_analyticOnNhd hc₀ hc a)
    hW (fun ζ hζ => ?_) (fun ζ hζ => ?_) k
  · have := abs_im_le_of_mem_closedBall hζ
    show c * |ζ.im| < π / 2
    nlinarith [Real.pi_pos]
  · apply norm_basisC_le hc₀ hc
    have := abs_im_le_of_mem_closedBall hζ
    nlinarith [Real.pi_pos]

/-- Derivatives of the value bump on the strip `|Im| < W`, from Cauchy's estimate on discs of
radius `π / (8 c₀)`. -/
theorem norm_iteratedDeriv_bumpC_le {c₀ W : ℝ} (hc₀ : 0 < c₀) (hcW : c₀ * W ≤ π / 8) (k : ℕ)
    {w : ℂ} (hw : |w.im| < W) :
    ‖iteratedDeriv k (bumpC c₀) w‖ ≤ k ! * 2 * (8 * c₀ / π) ^ k := by
  have hR : 0 < π / (8 * c₀) := by positivity
  have h := norm_iteratedDeriv_le_of_closedBall (poleFree_open c₀) (bumpC_analyticOnNhd hc₀.le)
    hR (M := 2) (z := w) (fun ζ hζ => ?_) (fun ζ hζ => ?_) k
  · refine h.trans (le_of_eq ?_)
    rw [div_pow, div_div_eq_mul_div, div_pow]
    field_simp
  · have := abs_im_le_of_mem_closedBall hζ
    show c₀ * |ζ.im| < π / 2
    have : c₀ * |ζ.im| ≤ c₀ * (|w.im| + π / (8 * c₀)) := mul_le_mul_of_nonneg_left this hc₀.le
    have h8 : c₀ * (π / (8 * c₀)) = π / 8 := by field_simp
    nlinarith [Real.pi_pos]
  · apply norm_bumpC_le hc₀.le
    have := abs_im_le_of_mem_closedBall hζ
    have : c₀ * |ζ.im| ≤ c₀ * (|w.im| + π / (8 * c₀)) := mul_le_mul_of_nonneg_left this hc₀.le
    have h8 : c₀ * (π / (8 * c₀)) = π / 8 := by field_simp
    nlinarith [Real.pi_pos]

end Hilbert16.ImplicitRoots
