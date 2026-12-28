import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBasis
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBump
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationEven
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationOdd
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.InterpolationBasis
import Hilbert16.ImplicitRoots.InterpolationFunctions
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.ImplicitRoots.StripTanh
/-!
# Real symmetry and decay of the interpolants

The interpolants commute with complex conjugation. Along the forward real ray
the value bump decays like `(c₀ t)⁻²`, so each interpolant returns to the
germ and, by Cauchy's estimate, all its positive real jets tend to zero.
-/

noncomputable section

namespace Hilbert16.ImplicitRoots

open Complex Set Filter Metric
open scoped Topology Real Nat ComplexConjugate
open Hilbert16.Blueprint

variable {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}

theorem iFun_conj (D : OrdinaryInterpolationDatum Q) (c c₀ : ℝ) (coeff : ℕ → Space n)
    (ev od : Space n) (z : ℂ) :
    iFun D c c₀ coeff ev od (conj z) = fun j => conj (iFun D c c₀ coeff ev od z j) := by
  funext j
  simp only [iFun, interpolationInitial, interpolationBump, interpolationBasis, map_add, map_mul,
    map_sub, map_pow, map_sum, map_one, Complex.conj_ofReal, ← Complex.tanh_conj]
  congr 3
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp [← Complex.tanh_conj]

theorem norm_bumpC_decay {c₀ : ℝ} (hc₀ : 0 < c₀) {w : ℂ} (hw : c₀ * |w.im| < π / 2)
    (hre : 0 < w.re) : ‖bumpC c₀ w‖ ≤ 1 / (c₀ * w.re) ^ 2 := by
  have h1 : |((c₀ : ℂ) * w).im| < π / 2 := by
    rw [im_mul_ofReal, abs_mul, abs_of_pos hc₀]; exact hw
  have hre' : ((c₀ : ℂ) * w).re = c₀ * w.re := by simp
  have hpos : 0 < c₀ * w.re := mul_pos hc₀ hre
  have h2 := norm_one_sub_tanh_sq_le_sinh h1 (by rw [hre']; exact hpos.ne')
  rw [hre'] at h2
  refine h2.trans (one_div_le_one_div_of_le (by positivity) ?_)
  exact pow_le_pow_left₀ hpos.le (Real.self_le_sinh_iff.mpr hpos.le) 2

theorem tendsto_inv_sq_shift {c₀ s : ℝ} (hc₀ : 0 < c₀) :
    Tendsto (fun t : ℝ => 1 / (c₀ * (t - s)) ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => c₀ * (t - s)) atTop atTop :=
    Tendsto.const_mul_atTop hc₀ (tendsto_atTop_add_const_right _ _ tendsto_id)
  have h2 : Tendsto (fun t : ℝ => (c₀ * (t - s)) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp h1
  refine (h2.inv_tendsto_atTop).congr fun t => ?_
  simp [one_div]

section Decay

variable (D : OrdinaryInterpolationDatum Q) {c c₀ W : ℝ} (hc₀ : 0 < c₀) (hc : c₀ ≤ c)
  (hW : 0 < W) (hcW : c * W ≤ π / 8) (coeff : ℕ → Space n) (ev od : Space n)
include hc₀ hc hW hcW

theorem iFun_return :
    Tendsto (fun t : ℝ => iFun D c c₀ coeff ev od t) atTop (𝓝 fun j => (b j : ℂ)) := by
  rw [tendsto_pi_nhds]
  intro j
  set K := ‖D.jet 0 - b‖ + iSize Q coeff ev od
  have hK : 0 ≤ K := by have := iSize_nonneg Q coeff ev od; positivity
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun t : ℝ => 1 / (c₀ * (t - D.anchor)) ^ 2 * K) atTop (𝓝 0) := by
    simpa using (tendsto_inv_sq_shift (s := D.anchor) hc₀).mul_const K
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop D.anchor] with t ht
  have h1 := norm_iFun_sub_germ_le D hc₀.le hc coeff ev od j (z := (t : ℂ)) (by simp; positivity)
  refine h1.trans ?_
  gcongr
  have := norm_bumpC_decay hc₀ (w := (t : ℂ) - D.anchor) (by simp; positivity) (by simp; linarith)
  simpa using this

theorem iFun_slow_jets (j : Fin n) {a : ℕ} (ha : 0 < a) :
    Tendsto (realJet a (fun t => (iRef D c c₀ coeff ev od t j : ℂ))) atTop (𝓝 0) := by
  have hc0 : 0 ≤ c := hc₀.le.trans hc
  set F : ℂ → ℂ := fun z => iFun D c c₀ coeff ev od z j
  have hFan := iFun_analyticOnNhd D hc₀.le hc coeff ev od j
  have hreal : realJet a (fun t => (iRef D c c₀ coeff ev od t j : ℂ)) =
      fun t : ℝ => iteratedDeriv a F (t : ℂ) := by
    funext t
    have h1 := realJet_restrict (poleFree_open c) hFan a (x := t)
      (by show c * |(t : ℂ).im| < π / 2; simp [Real.pi_pos])
    rw [← h1]
    congr 1
    funext s
    simp only [F, iFun_ofReal]
  rw [hreal]
  set G : ℂ → ℂ := fun z => F z - (b j : ℂ)
  have hFG : iteratedDeriv a F = iteratedDeriv a G := by
    have : F = fun z => (b j : ℂ) + G z := by funext z; simp [G]
    rw [this]; funext x; exact iteratedDeriv_const_add ha _
  have hGan : AnalyticOnNhd ℂ G (poleFree c) := fun z hz => (hFan z hz).sub analyticAt_const
  set K := ‖D.jet 0 - b‖ + iSize Q coeff ev od
  have hK : 0 ≤ K := by have := iSize_nonneg Q coeff ev od; positivity
  rw [hFG, tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun t : ℝ => a ! * (K * (1 / (c₀ * (t - (D.anchor + W))) ^ 2)) / W ^ a)
      atTop (𝓝 0) := by
    have := ((tendsto_inv_sq_shift (s := D.anchor + W) hc₀).const_mul K).const_mul (a ! : ℝ)
    simpa using this.div_const (W ^ a)
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop (D.anchor + W)] with t ht
  refine norm_iteratedDeriv_le_of_closedBall (poleFree_open c) hGan hW (fun ζ hζ => ?_)
    (fun ζ hζ => ?_) a
  · have := abs_im_le_of_mem_closedBall hζ
    show c * |ζ.im| < π / 2
    simp only [ofReal_im, abs_zero, zero_add] at this
    nlinarith [mul_le_mul_of_nonneg_left this hc0, Real.pi_pos]
  · have him := abs_im_le_of_mem_closedBall hζ
    simp only [ofReal_im, abs_zero, zero_add] at him
    have hre : t - W ≤ ζ.re := by
      have := Complex.abs_re_le_norm (ζ - t)
      rw [mem_closedBall, dist_eq_norm] at hζ
      have h2 : |ζ.re - t| ≤ W := by simpa using this.trans hζ
      linarith [neg_abs_le (ζ.re - t)]
    have h1 := norm_iFun_sub_germ_le D hc₀.le hc coeff ev od j (z := ζ)
      (by nlinarith [mul_le_mul_of_nonneg_left him hc0, Real.pi_pos])
    refine h1.trans ?_
    rw [mul_comm]
    gcongr
    have hpos : 0 < (ζ - D.anchor).re := by simp; linarith
    refine (norm_bumpC_decay hc₀ (w := ζ - D.anchor) (by
      simp only [sub_im, ofReal_im, sub_zero]
      nlinarith [mul_le_mul_of_nonneg_left him hc₀.le, mul_le_mul_of_nonneg_left hc hW.le,
        Real.pi_pos]) hpos).trans ?_
    have hpos2 : 0 < t - (D.anchor + W) := by linarith
    apply one_div_le_one_div_of_le (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    apply mul_le_mul_of_nonneg_left _ hc₀.le
    simp; linarith

end Decay

end Hilbert16.ImplicitRoots
