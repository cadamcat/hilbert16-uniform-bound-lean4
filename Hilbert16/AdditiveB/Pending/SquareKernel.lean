import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveB.LateralDefs
import Hilbert16.AdditiveB.Pending.SegmentTransport
/-! # The scalar transport kernel on a square away from the obstacle -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open MeasureTheory

private lemma norm_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  simpa [Complex.re_add_im] using norm_add_le (z.re : ℂ) (z.im * Complex.I)

private lemma abs_log_sub_log_le {u v m : ℝ} (hm : 0 < m) (hu : m ≤ u) (hv : m ≤ v) :
    |Real.log u - Real.log v| ≤ |u - v| / m := by
  have hu_pos : 0 < u := hm.trans_le hu
  have hv_pos : 0 < v := hm.trans_le hv
  rcases le_total u v with hle | hle
  · have h_abs_log : |Real.log u - Real.log v| = Real.log v - Real.log u := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hu_pos hle))]
    have h_abs_sub : |u - v| = v - u := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    rw [h_abs_log, h_abs_sub]
    calc Real.log v - Real.log u = Real.log (v / u) := by rw [Real.log_div hv_pos.ne' hu_pos.ne']
      _ ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
      _ = (v - u) / u := by rw [sub_div, div_self hu_pos.ne']
      _ ≤ (v - u) / m := div_le_div_of_nonneg_left (sub_nonneg.mpr hle) hm hu
  · have h_abs_log : |Real.log u - Real.log v| = Real.log u - Real.log v :=
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hv_pos hle))
    have h_abs_sub : |u - v| = u - v :=
      abs_of_nonneg (sub_nonneg.mpr hle)
    rw [h_abs_log, h_abs_sub]
    calc Real.log u - Real.log v = Real.log (u / v) := by rw [Real.log_div hu_pos.ne' hv_pos.ne']
      _ ≤ u / v - 1 := Real.log_le_sub_one_of_pos (div_pos hu_pos hv_pos)
      _ = (u - v) / v := by rw [sub_div, div_self hv_pos.ne']
      _ ≤ (u - v) / m := div_le_div_of_nonneg_left (sub_nonneg.mpr hle) hm hv

private lemma residualSquare_norm_ge {w₀ : ℂ} {P : ℝ} {σ : ℂ}
    (h4P : 4 * P ≤ ‖w₀‖) (hσ : σ ∈ residualSquare w₀ P) :
    ‖w₀‖ / 2 ≤ ‖σ‖ := by
  have hsub : ‖σ - w₀‖ ≤ 2 * P := by
    calc ‖σ - w₀‖ ≤ |(σ - w₀).re| + |(σ - w₀).im| := norm_le_abs_re_add_abs_im _
    _ ≤ P + P := add_le_add hσ.1 hσ.2
    _ = 2 * P := by ring
  have htri : ‖w₀‖ ≤ ‖w₀ - σ‖ + ‖σ‖ := by
    calc ‖w₀‖ = ‖(w₀ - σ) + σ‖ := by rw [sub_add_cancel]
    _ ≤ ‖w₀ - σ‖ + ‖σ‖ := norm_add_le _ _
  rw [norm_sub_rev] at htri
  linarith

private lemma residualSquare_pos {w₀ : ℂ} {P : ℝ} {σ : ℂ}
    (hP : 0 < P) (h4P : 4 * P ≤ ‖w₀‖) (hσ : σ ∈ residualSquare w₀ P) :
    0 < ‖σ‖ := by
  have := residualSquare_norm_ge h4P hσ
  have : 0 < ‖w₀‖ := by linarith
  linarith

private lemma residualSquare_ne_zero {w₀ : ℂ} {P : ℝ} {σ : ℂ}
    (hP : 0 < P) (h4P : 4 * P ≤ ‖w₀‖) (hσ : σ ∈ residualSquare w₀ P) :
    σ ≠ 0 := by
  intro h
  have := residualSquare_pos hP h4P hσ
  rw [h, norm_zero] at this
  linarith

private lemma residualSquareStart_mem {w₀ : ℂ} {P : ℝ} {Δ : ℤ} {σ : ℂ}
    (hP : 0 ≤ P) (hσ : σ ∈ residualSquare w₀ P) :
    residualSquareStart w₀ P Δ σ ∈ residualSquare w₀ P := by
  dsimp [residualSquare, residualSquareStart]
  constructor
  · split_ifs
    · have : w₀.re - P - w₀.re = -P := by ring
      rw [this, abs_neg, abs_of_nonneg hP]
    · have : w₀.re + P - w₀.re = P := by ring
      rw [this, abs_of_nonneg hP]
  · exact hσ.2

private lemma residualSquare_segment_mem {w₀ : ℂ} {P : ℝ} {Δ : ℤ} {σ : ℂ}
    (hP : 0 ≤ P) (hσ : σ ∈ residualSquare w₀ P) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    residualSquareStart w₀ P Δ σ + (τ : ℂ) * (σ - residualSquareStart w₀ P Δ σ) ∈
      residualSquare w₀ P := by
  set a := residualSquareStart w₀ P Δ σ
  have ha : a ∈ residualSquare w₀ P := residualSquareStart_mem hP hσ
  have him_sub : (σ - a).im = 0 := by
    change σ.im - a.im = 0
    dsimp [a, residualSquareStart]
    ring
  dsimp [residualSquare]
  constructor
  · change |(a + (τ : ℂ) * (σ - a) - w₀).re| ≤ P
    have hre : (a + (τ : ℂ) * (σ - a) - w₀).re =
        (1 - τ) * (a - w₀).re + τ * (σ - w₀).re := by
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      ring
    rw [hre]
    have h1 : |(1 - τ) * (a - w₀).re + τ * (σ - w₀).re| ≤
        |(1 - τ) * (a - w₀).re| + |τ * (σ - w₀).re| := abs_add_le _ _
    have h2 : |(1 - τ) * (a - w₀).re| = (1 - τ) * |(a - w₀).re| := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hτ.2)]
    have h3 : |τ * (σ - w₀).re| = τ * |(σ - w₀).re| := by
      rw [abs_mul, abs_of_nonneg hτ.1]
    rw [h2, h3] at h1
    have h4 : (1 - τ) * |(a - w₀).re| ≤ (1 - τ) * P :=
      mul_le_mul_of_nonneg_left ha.1 (sub_nonneg.mpr hτ.2)
    have h5 : τ * |(σ - w₀).re| ≤ τ * P :=
      mul_le_mul_of_nonneg_left hσ.1 hτ.1
    linarith
  · change |(a + (τ : ℂ) * (σ - a) - w₀).im| ≤ P
    have him : (a + (τ : ℂ) * (σ - a) - w₀).im = (σ - w₀).im := by
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      dsimp [a, residualSquareStart]
      ring
    rw [him]
    exact hσ.2

private lemma residualSquare_chord_im_zero {w₀ : ℂ} {P : ℝ} {Δ : ℤ} {σ : ℂ} :
    (σ - residualSquareStart w₀ P Δ σ).im = 0 := by
  dsimp [residualSquareStart]
  ring

private lemma residualSquare_chord_eq_re {w₀ : ℂ} {P : ℝ} {Δ : ℤ} {σ : ℂ} :
    σ - residualSquareStart w₀ P Δ σ = ((σ - residualSquareStart w₀ P Δ σ).re : ℂ) := by
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im]
    exact residualSquare_chord_im_zero

private lemma residualSquare_chord_norm {w₀ : ℂ} {P : ℝ} {Δ : ℤ} {σ : ℂ} :
    ‖σ - residualSquareStart w₀ P Δ σ‖ = |(σ - residualSquareStart w₀ P Δ σ).re| := by
  nth_rw 1 [residualSquare_chord_eq_re]
  exact RCLike.norm_ofReal _

private lemma residualSquare_chord_dir {w₀ : ℂ} {P : ℝ} {Δ : ℤ} {σ : ℂ}
    (hΔ : Δ ≠ 0) (hσ : σ ∈ residualSquare w₀ P) :
    0 ≤ (Δ : ℝ) * (σ - residualSquareStart w₀ P Δ σ).re := by
  have ⟨hle1, hle2⟩ := abs_le.mp hσ.1
  have hre1 : (σ - w₀).re = σ.re - w₀.re := Complex.sub_re σ w₀
  rw [hre1] at hle1 hle2
  dsimp [residualSquareStart]
  split_ifs with hpos
  · have hΔpos : 0 < (Δ : ℝ) := by exact_mod_cast hpos
    have hre : 0 ≤ σ.re - (w₀.re - P) := by linarith
    exact mul_nonneg hΔpos.le hre
  · have hΔneg : (Δ : ℝ) < 0 := by
      have : Δ < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hΔ
      exact_mod_cast this
    have hre : σ.re - (w₀.re + P) ≤ 0 := by linarith
    have h1 : 0 ≤ -(Δ : ℝ) := by linarith
    have h2 : 0 ≤ -(σ.re - (w₀.re + P)) := by linarith
    calc 0 ≤ -(Δ : ℝ) * -(σ.re - (w₀.re + P)) := mul_nonneg h1 h2
      _ = (Δ : ℝ) * (σ.re - (w₀.re + P)) := by ring

private lemma residualSquare_chord_slope {w₀ : ℂ} {P : ℝ} {Δ : ℤ} {σ : ℂ} :
    8 * ‖σ - residualSquareStart w₀ P Δ σ‖ ≤ 9 * |(σ - residualSquareStart w₀ P Δ σ).re| := by
  rw [residualSquare_chord_norm]
  linarith [abs_nonneg (σ - residualSquareStart w₀ P Δ σ).re]

private lemma residualSquare_depth_le_chord {w₀ : ℂ} {P : ℝ} {Δ : ℤ} {σ : ℂ}
    (hσ : σ ∈ residualSquare w₀ P) :
    residualSquareDepth w₀ P σ ≤ |(σ - residualSquareStart w₀ P Δ σ).re| := by
  dsimp [residualSquareDepth, residualSquareStart]
  have ⟨hle1, hle2⟩ := abs_le.mp hσ.1
  have hre1 : (σ - w₀).re = σ.re - w₀.re := Complex.sub_re σ w₀
  rw [hre1] at hle1 hle2
  split_ifs with hpos
  · have hre : 0 ≤ σ.re - (w₀.re - P) := by linarith
    rw [abs_of_nonneg hre]
    have : -(σ.re - w₀.re) ≤ |σ.re - w₀.re| := neg_le_abs _
    linarith
  · have hre : σ.re - (w₀.re + P) ≤ 0 := by linarith
    rw [abs_of_nonpos hre]
    have : σ.re - w₀.re ≤ |σ.re - w₀.re| := le_abs_self _
    linarith

private lemma residualSquare_depth_lipschitz {w₀ : ℂ} {P : ℝ} {Δ : ℤ} {σ : ℂ}
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    residualSquareDepth w₀ P σ - (1 - τ) * |(σ - residualSquareStart w₀ P Δ σ).re| ≤
      residualSquareDepth w₀ P (residualSquareStart w₀ P Δ σ +
        (τ : ℂ) * (σ - residualSquareStart w₀ P Δ σ)) := by
  set a := residualSquareStart w₀ P Δ σ
  set σ_τ := a + (τ : ℂ) * (σ - a)
  dsimp [residualSquareDepth]
  have hre : (σ_τ.re - w₀.re) - (σ.re - w₀.re) = (τ - 1) * (σ.re - a.re) := by
    change (a + (τ : ℂ) * (σ - a)).re - w₀.re - (σ.re - w₀.re) = (τ - 1) * (σ.re - a.re)
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hdiff : |σ_τ.re - w₀.re| - |σ.re - w₀.re| ≤ (1 - τ) * |σ.re - a.re| := by
    calc |σ_τ.re - w₀.re| - |σ.re - w₀.re| ≤ |(σ_τ.re - w₀.re) - (σ.re - w₀.re)| := sub_le_iff_le_add.mpr (by
      have := abs_add_le (σ.re - w₀.re) ((σ_τ.re - w₀.re) - (σ.re - w₀.re))
      have hcancel : (σ.re - w₀.re) + ((σ_τ.re - w₀.re) - (σ.re - w₀.re)) = (σ_τ.re - w₀.re) := by ring
      rw [hcancel] at this
      linarith)
    _ = |(τ - 1) * (σ.re - a.re)| := by rw [hre]
    _ = |τ - 1| * |σ.re - a.re| := abs_mul _ _
    _ = (1 - τ) * |σ.re - a.re| := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hτ.2)]
  linarith

private lemma rpow_div_bound {K : ℝ} (hK : 0 ≤ K) {Δ : ℤ} {κ : ℝ}
    (hκ : |κ| ≤ K * |(Δ : ℝ)|) {w₀ : ℂ} (hK_w0 : 16 * K ≤ ‖w₀‖)
    {u v : ℂ} (hu : ‖w₀‖ / 2 ≤ ‖u‖) (hv : ‖w₀‖ / 2 ≤ ‖v‖) (hw0 : 0 < ‖w₀‖) :
    Real.rpow ‖u‖ κ * Real.rpow ‖v‖ (-κ) ≤ Real.exp (|(Δ : ℝ)| * ‖u - v‖ / 8) := by
  have hm : 0 < ‖w₀‖ / 2 := half_pos hw0
  have hlog_le := abs_log_sub_log_le hm hu hv
  have hdiff : |‖u‖ - ‖v‖| ≤ ‖u - v‖ := by
    have h1 : ‖u‖ - ‖v‖ ≤ ‖u - v‖ := norm_sub_norm_le u v
    have h2 : ‖v‖ - ‖u‖ ≤ ‖u - v‖ := by
      have := norm_sub_norm_le v u
      rw [norm_sub_rev v u] at this
      exact this
    exact abs_le.mpr ⟨by linarith, h1⟩
  have hlog : |Real.log ‖u‖ - Real.log ‖v‖| ≤ 2 * ‖u - v‖ / ‖w₀‖ := by
    calc |Real.log ‖u‖ - Real.log ‖v‖| ≤ |‖u‖ - ‖v‖| / (‖w₀‖ / 2) := hlog_le
      _ ≤ ‖u - v‖ / (‖w₀‖ / 2) := div_le_div_of_nonneg_right hdiff hm.le
      _ = 2 * ‖u - v‖ / ‖w₀‖ := by ring
  have hprod : κ * (Real.log ‖u‖ - Real.log ‖v‖) ≤ |(Δ : ℝ)| * ‖u - v‖ / 8 := by
    have hle1 : κ * (Real.log ‖u‖ - Real.log ‖v‖) ≤ |κ| * |Real.log ‖u‖ - Real.log ‖v‖| := by
      calc κ * (Real.log ‖u‖ - Real.log ‖v‖) ≤ |κ * (Real.log ‖u‖ - Real.log ‖v‖)| := le_abs_self _
      _ = |κ| * |Real.log ‖u‖ - Real.log ‖v‖| := abs_mul κ _
    have hle2 : |κ| * |Real.log ‖u‖ - Real.log ‖v‖| ≤ (K * |(Δ : ℝ)|) * (2 * ‖u - v‖ / ‖w₀‖) :=
      mul_le_mul hκ hlog (abs_nonneg _) (mul_nonneg hK (abs_nonneg _))
    have hle3 : (K * |(Δ : ℝ)|) * (2 * ‖u - v‖ / ‖w₀‖) ≤ |(Δ : ℝ)| * ‖u - v‖ / 8 := by
      by_cases hK0 : K = 0
      · subst hK0; simp; positivity
      · have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
        have hdiv : 2 * K / ‖w₀‖ ≤ 1 / 8 := by
          rw [div_le_iff₀ hw0]
          linarith
        calc (K * |(Δ : ℝ)|) * (2 * ‖u - v‖ / ‖w₀‖)
          _ = (2 * K / ‖w₀‖) * (|(Δ : ℝ)| * ‖u - v‖) := by ring
          _ ≤ (1 / 8) * (|(Δ : ℝ)| * ‖u - v‖) :=
            mul_le_mul_of_nonneg_right hdiv (mul_nonneg (abs_nonneg _) (norm_nonneg _))
          _ = |(Δ : ℝ)| * ‖u - v‖ / 8 := by ring
    linarith
  have hu_pos : 0 < ‖u‖ := hm.trans_le hu
  have hv_pos : 0 < ‖v‖ := hm.trans_le hv
  change (‖u‖ ^ κ) * (‖v‖ ^ (-κ)) ≤ Real.exp (|(Δ : ℝ)| * ‖u - v‖ / 8)
  rw [Real.rpow_def_of_pos hu_pos, Real.rpow_def_of_pos hv_pos]
  rw [← Real.exp_add]
  have hrew : Real.log ‖u‖ * κ + Real.log ‖v‖ * (-κ) = κ * (Real.log ‖u‖ - Real.log ‖v‖) := by ring
  rw [hrew]
  exact Real.exp_le_exp.mpr hprod

private lemma integral_exp_decay_le (u : ℝ) :
    ∫ τ in (0 : ℝ)..1, u * Real.exp (u * (τ - 1)) ≤ 1 := by
  have hd : ∀ τ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ => Real.exp (u * (τ - 1))) (u * Real.exp (u * (τ - 1))) τ := by
    intro τ _
    have hsub : HasDerivAt (fun τ => τ - 1) 1 τ :=
      (hasDerivAt_sub_const_iff 1).mpr (hasDerivAt_id' τ)
    have h1 : HasDerivAt (fun τ => u * (τ - 1)) u τ := by
      simpa using HasDerivAt.const_mul u hsub
    have hexp := HasDerivAt.exp h1
    rw [mul_comm] at hexp
    exact hexp
  have hint : IntervalIntegrable (fun τ => u * Real.exp (u * (τ - 1))) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    apply Continuous.continuousOn
    fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [hFTC]
  simp only [sub_self, mul_zero, Real.exp_zero]
  have h0 : 0 ≤ Real.exp (u * (0 - 1)) := (Real.exp_pos _).le
  linarith

private lemma mul_integral_exp_decay_le {c ℓ : ℝ} (hc : 0 < c) (hℓ : 0 ≤ ℓ) :
    ℓ * ∫ τ in (0 : ℝ)..1, Real.exp (-c * ℓ * (1 - τ)) ≤ 1 / c := by
  by_cases hℓ0 : ℓ = 0
  · simp [hℓ0, hc.le]
  · have hℓpos : 0 < ℓ := lt_of_le_of_ne hℓ (Ne.symm hℓ0)
    have hrew : (fun τ => Real.exp (-c * ℓ * (1 - τ))) = fun τ => Real.exp ((c * ℓ) * (τ - 1)) := by
      ext τ
      congr 1
      ring
    rw [hrew]
    have hu_int : (c * ℓ) * ∫ τ in (0 : ℝ)..1, Real.exp ((c * ℓ) * (τ - 1)) ≤ 1 := by
      have hint : IntervalIntegrable (fun τ => Real.exp ((c * ℓ) * (τ - 1))) volume 0 1 := by
        apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
        apply Continuous.continuousOn
        fun_prop
      rw [← intervalIntegral.integral_const_mul]
      exact integral_exp_decay_le (c * ℓ)
    rw [le_div_iff₀ hc]
    calc (ℓ * ∫ τ in (0 : ℝ)..1, Real.exp ((c * ℓ) * (τ - 1))) * c
      _ = (c * ℓ) * ∫ τ in (0 : ℝ)..1, Real.exp ((c * ℓ) * (τ - 1)) := by ring
      _ ≤ 1 := hu_int


/- Proof sketch. Take `J₀ := 3`. Fix `σ` in the square and let `a := residualSquareStart w₀ P Δ σ`
(in the square: same imaginary part, real part on a vertical side), `b := σ`; the segment from
`a` to `b` is horizontal and lies in the square (convex), so `8 ‖b - a‖ ≤ 9 |Re (b - a)|`
(equality of norms) and `0 ≤ Δ Re (b - a)` (start on the damping side). Every point of the
square has modulus in `[‖w₀‖ / 2, 2 ‖w₀‖]` (`√2 P ≤ ‖w₀‖ / 2` by `4 P ≤ ‖w₀‖`), so it is nonzero.
Apply `residual_segment_transport` (continuity on `[0, 1]` from `ContinuousOn` on the square and
the affine parametrization; `HasDerivAt` at interior points from the hypothesis) and divide by
`‖b‖ ^ κ`. Power term: `|log ‖σ_τ‖ - log ‖b‖| ≤ ‖b - σ_τ‖ / (‖w₀‖ / 2)` (mean value along the
segment), so `(‖σ_τ‖ / ‖b‖) ^ κ ≤ exp (2 |κ| ‖b - σ_τ‖ / ‖w₀‖) ≤ exp (|Δ| ‖b - σ_τ‖ / 8)` by
`|κ| ≤ K |Δ|` and `16 K ≤ ‖w₀‖`; the net damping rate is `(23/32 - 4/32) |Δ| ≥ 19/32`.
Decay: the depth is `1`-Lipschitz along horizontal lines and `depth σ ≤ |Re (σ - a)|` (it is `0`
at `a`), so `exp (-(19/32) ℓ) B ≤ B exp (-(depth σ / 4))` and
`∫ exp (-(19/32) s) (M exp (-(depth (σ_s) / 4)) + M') ds ≤ (32/11) M exp (-(depth σ / 4)) + (32/19) M'`.
Both constants are `≤ 3`. -/
private lemma intervalIntegrable_transport_integrand
    (Δ : ℤ) (κ : ℝ) {F : ℂ → ℂ} {a b : ℂ}
    (hFc : ContinuousOn (fun τ : ℝ => F (a + (τ : ℂ) * (b - a))) (Icc 0 1))
    (h0 : ∀ τ ∈ Icc (0 : ℝ) 1, a + (τ : ℂ) * (b - a) ≠ 0) :
    IntervalIntegrable
      (fun τ => Real.exp (-(23 / 32 * |(Δ : ℝ)| * |(b - a).re| * (1 - τ))) *
        (Real.rpow ‖a + (τ : ℂ) * (b - a)‖ κ * ‖F (a + (τ : ℂ) * (b - a))‖))
      volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  have h1 : Continuous (fun τ : ℝ => Real.exp (-(23 / 32 * |(Δ : ℝ)| * |(b - a).re| * (1 - τ)))) := by
    fun_prop
  have hline : Continuous (fun τ : ℝ => a + (τ : ℂ) * (b - a)) := by
    fun_prop
  have hline_norm : Continuous (fun τ : ℝ => ‖a + (τ : ℂ) * (b - a)‖) :=
    continuous_norm.comp hline
  have h2 : ContinuousOn (fun τ : ℝ => Real.rpow ‖a + (τ : ℂ) * (b - a)‖ κ) (Icc 0 1) := by
    intro τ hτ
    have hne : ‖a + (τ : ℂ) * (b - a)‖ ≠ 0 := norm_ne_zero_iff.mpr (h0 τ hτ)
    exact (hline_norm.continuousAt.rpow_const (Or.inl hne)).continuousWithinAt
  have h3 : ContinuousOn (fun τ : ℝ => ‖F (a + (τ : ℂ) * (b - a))‖) (Icc 0 1) :=
    continuous_norm.comp_continuousOn hFc
  exact h1.continuousOn.mul (h2.mul h3)

/-- On a square of half-side `P ≤ ‖w₀‖ / 4` about a point with `‖w₀‖ ≥ 16 K`, a solution of the
scalar transport equation `e' = F - (Δ (1 + Z) + κ / w) e` with `|κ| ≤ K |Δ|` and `‖Z‖ ≤ 1/4`,
bounded by `B` at the starts of the horizontal chords on the damping side, is bounded by
`J₀ ((B + M) exp (-(depth / 4)) + M')` when the forcing is at most
`M exp (-(depth / 4)) + M'`. The power term costs nothing there.
Source: `06-additive.tex:333–347,594–604`. -/
theorem residual_square_kernel (K : ℝ) (hK : 0 ≤ K) :
    ∃ J₀ : ℝ, 0 < J₀ ∧
      ∀ (Δ : ℤ), Δ ≠ 0 → ∀ (κ : ℝ), |κ| ≤ K * |(Δ : ℝ)| →
      ∀ (w₀ : ℂ) (P : ℝ), 0 < P → 4 * P ≤ ‖w₀‖ → 16 * K ≤ ‖w₀‖ →
      ∀ (Z e F : ℂ → ℂ) (B M M' : ℝ), 0 ≤ B → 0 ≤ M → 0 ≤ M' →
      ContinuousOn Z (residualSquare w₀ P) →
      (∀ σ ∈ residualSquare w₀ P, ‖Z σ‖ ≤ 1 / 4) →
      ContinuousOn F (residualSquare w₀ P) →
      (∀ σ ∈ residualSquare w₀ P,
        ‖F σ‖ ≤ M * Real.exp (-(residualSquareDepth w₀ P σ / 4)) + M') →
      ContinuousOn e (residualSquare w₀ P) →
      (∀ σ ∈ residualSquare w₀ P,
        HasDerivAt e (F σ - ((Δ : ℂ) * (1 + Z σ) + (κ : ℂ) / σ) * e σ) σ) →
      (∀ σ ∈ residualSquare w₀ P, ‖e (residualSquareStart w₀ P Δ σ)‖ ≤ B) →
      ∀ σ ∈ residualSquare w₀ P,
        ‖e σ‖ ≤ J₀ * ((B + M) * Real.exp (-(residualSquareDepth w₀ P σ / 4)) + M') := by
  use 3
  refine ⟨by norm_num, ?_⟩
  intro Δ hΔ κ hκ w₀ P hP h4P h16K Z e F B M M' hB hM hM' hZc hZ hFc hF hec he he_start σ hσ
  set a := residualSquareStart w₀ P Δ σ
  set b := σ
  have ha_mem : a ∈ residualSquare w₀ P := residualSquareStart_mem hP.le hσ
  have hseg_mem : ∀ τ ∈ Icc (0 : ℝ) 1, a + (τ : ℂ) * (b - a) ∈ residualSquare w₀ P :=
    fun τ hτ => residualSquare_segment_mem hP.le hσ hτ
  have h0 : ∀ τ ∈ Icc (0 : ℝ) 1, a + (τ : ℂ) * (b - a) ≠ 0 :=
    fun τ hτ => residualSquare_ne_zero hP h4P (hseg_mem τ hτ)
  have hZ_le : ∀ τ ∈ Icc (0 : ℝ) 1, ‖Z (a + (τ : ℂ) * (b - a))‖ ≤ 1 / 4 :=
    fun τ hτ => hZ _ (hseg_mem τ hτ)
  have hline_c : Continuous (fun τ : ℝ => a + (τ : ℂ) * (b - a)) := by
    fun_prop
  have hZc_seg : ContinuousOn (fun τ : ℝ => Z (a + (τ : ℂ) * (b - a))) (Icc 0 1) :=
    hZc.comp hline_c.continuousOn (fun τ hτ => hseg_mem τ hτ)
  have hFc_seg : ContinuousOn (fun τ : ℝ => F (a + (τ : ℂ) * (b - a))) (Icc 0 1) :=
    hFc.comp hline_c.continuousOn (fun τ hτ => hseg_mem τ hτ)
  have hec_seg : ContinuousOn (fun τ : ℝ => e (a + (τ : ℂ) * (b - a))) (Icc 0 1) :=
    hec.comp hline_c.continuousOn (fun τ hτ => hseg_mem τ hτ)
  have he_seg : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt e
      (F (a + (τ : ℂ) * (b - a)) - ((Δ : ℂ) * (1 + Z (a + (τ : ℂ) * (b - a))) +
        (κ : ℂ) / (a + (τ : ℂ) * (b - a))) * e (a + (τ : ℂ) * (b - a)))
      (a + (τ : ℂ) * (b - a)) :=
    fun τ hτ => he _ (hseg_mem τ ⟨hτ.1.le, hτ.2.le⟩)
  have hdir : 0 ≤ (Δ : ℝ) * (b - a).re := residualSquare_chord_dir hΔ hσ
  have hslope : 8 * ‖b - a‖ ≤ 9 * |(b - a).re| := residualSquare_chord_slope
  have htrans := residual_segment_transport h0 hZ_le hZc_seg hFc_seg hec_seg he_seg hdir hslope
  set ℓ := |(b - a).re|
  set d := residualSquareDepth w₀ P σ
  have hba_norm : ‖b - a‖ = ℓ := residualSquare_chord_norm
  have hℓ0 : 0 ≤ ℓ := abs_nonneg _
  have hd0 : 0 ≤ d := sub_nonneg.mpr hσ.1
  have hd_le_ℓ : d ≤ ℓ := residualSquare_depth_le_chord hσ
  have hΔ1 : 1 ≤ |(Δ : ℝ)| := by
    have : 1 ≤ |Δ| := Int.one_le_abs hΔ
    exact_mod_cast this
  have hw0_pos : 0 < ‖w₀‖ := by linarith
  have hb_ge : ‖w₀‖ / 2 ≤ ‖b‖ := residualSquare_norm_ge h4P hσ
  have ha_ge : ‖w₀‖ / 2 ≤ ‖a‖ := residualSquare_norm_ge h4P ha_mem
  have hb_pos : 0 < ‖b‖ := residualSquare_pos hP h4P hσ
  have ha_pos : 0 < ‖a‖ := residualSquare_pos hP h4P ha_mem
  have hinv_pos : 0 < Real.rpow ‖b‖ (-κ) := Real.rpow_pos_of_pos hb_pos (-κ)
  have h_cancel : Real.rpow ‖b‖ (-κ) * Real.rpow ‖b‖ κ = 1 := by
    change (‖b‖ ^ (-κ)) * (‖b‖ ^ κ) = 1
    rw [← Real.rpow_add hb_pos]
    ring_nf
    exact Real.rpow_zero ‖b‖
  have h_lhs : Real.rpow ‖b‖ (-κ) * (Real.rpow ‖b‖ κ * ‖e b‖) = ‖e b‖ := by
    rw [← mul_assoc, h_cancel, one_mul]
  have hmul := mul_le_mul_of_nonneg_left htrans hinv_pos.le
  rw [h_lhs, mul_add] at hmul
  have hrpow_a := rpow_div_bound hK hκ h16K ha_ge hb_ge hw0_pos
  have hab : ‖a - b‖ = ℓ := by rw [norm_sub_rev, hba_norm]
  rw [hab] at hrpow_a
  have hexp_prod : Real.exp (-(23 / 32 * |(Δ : ℝ)| * ℓ)) * (Real.rpow ‖a‖ κ * Real.rpow ‖b‖ (-κ)) ≤
      Real.exp (-(19 / 32) * |(Δ : ℝ)| * ℓ) := by
    calc Real.exp (-(23 / 32 * |(Δ : ℝ)| * ℓ)) * (Real.rpow ‖a‖ κ * Real.rpow ‖b‖ (-κ))
      _ ≤ Real.exp (-(23 / 32 * |(Δ : ℝ)| * ℓ)) * Real.exp (|(Δ : ℝ)| * ℓ / 8) :=
        mul_le_mul_of_nonneg_left hrpow_a (Real.exp_pos _).le
      _ = Real.exp (-(23 / 32 * |(Δ : ℝ)| * ℓ) + |(Δ : ℝ)| * ℓ / 8) := by rw [← Real.exp_add]
      _ = Real.exp (-(19 / 32) * |(Δ : ℝ)| * ℓ) := by
        congr 1; ring
  have hexp_decay : Real.exp (-(19 / 32) * |(Δ : ℝ)| * ℓ) ≤ Real.exp (-(d / 4)) := by
    have h1 : -(19 / 32 : ℝ) * |(Δ : ℝ)| * ℓ ≤ -(19 / 32 : ℝ) * ℓ := by
      have : 1 * ((19 / 32 : ℝ) * ℓ) ≤ |(Δ : ℝ)| * ((19 / 32 : ℝ) * ℓ) :=
        mul_le_mul_of_nonneg_right hΔ1 (by linarith)
      linarith
    have h2 : -(19 / 32 : ℝ) * ℓ ≤ -(d / 4) := by
      calc -(19 / 32 : ℝ) * ℓ ≤ -(19 / 32 : ℝ) * d := by linarith
        _ ≤ -(1 / 4 : ℝ) * d := by linarith
        _ = -(d / 4) := by ring
    exact Real.exp_le_exp.mpr (h1.trans h2)
  have hea_le : ‖e a‖ ≤ B := he_start σ hσ
  have hT1_le : Real.rpow ‖b‖ (-κ) * (Real.exp (-(23 / 32 * |(Δ : ℝ)| * |(b - a).re|)) *
      (Real.rpow ‖a‖ κ * ‖e a‖)) ≤ B * Real.exp (-(d / 4)) := by
    calc Real.rpow ‖b‖ (-κ) * (Real.exp (-(23 / 32 * |(Δ : ℝ)| * |(b - a).re|)) * (Real.rpow ‖a‖ κ * ‖e a‖))
      _ = (Real.exp (-(23 / 32 * |(Δ : ℝ)| * ℓ)) * (Real.rpow ‖a‖ κ * Real.rpow ‖b‖ (-κ))) * ‖e a‖ := by ring
      _ ≤ Real.exp (-(d / 4)) * B := mul_le_mul (hexp_prod.trans hexp_decay) hea_le (norm_nonneg _) (Real.exp_pos _).le
      _ = B * Real.exp (-(d / 4)) := by ring
  let f_int := fun τ : ℝ => Real.rpow ‖b‖ (-κ) * (Real.exp (-(23 / 32 * |(Δ : ℝ)| * ℓ * (1 - τ))) *
    (Real.rpow ‖a + (τ : ℂ) * (b - a)‖ κ * ‖F (a + (τ : ℂ) * (b - a))‖))
  let g_int := fun τ : ℝ => (M * Real.exp (-(d / 4))) * Real.exp (-(11 / 32) * ℓ * (1 - τ)) +
    M' * Real.exp (-(19 / 32) * ℓ * (1 - τ))
  have h_int_orig := intervalIntegrable_transport_integrand Δ κ hFc_seg h0
  have hf_int : IntervalIntegrable f_int volume 0 1 := by
    change IntervalIntegrable (fun τ => Real.rpow ‖b‖ (-κ) * (Real.exp (-(23 / 32 * |(Δ : ℝ)| * |(b - a).re| * (1 - τ))) *
      (Real.rpow ‖a + (τ : ℂ) * (b - a)‖ κ * ‖F (a + (τ : ℂ) * (b - a))‖))) volume 0 1
    exact h_int_orig.const_mul (Real.rpow ‖b‖ (-κ))
  have hg_cont : Continuous g_int := by
    dsimp [g_int]; fun_prop
  have hg_int : IntervalIntegrable g_int volume 0 1 := hg_cont.intervalIntegrable 0 1
  have h_integrand_le : ∀ τ ∈ Icc (0 : ℝ) 1, f_int τ ≤ g_int τ := by
    intro τ hτ
    set σ_τ := a + (τ : ℂ) * (b - a)
    have hστ_mem : σ_τ ∈ residualSquare w₀ P := hseg_mem τ hτ
    have hστ_ge : ‖w₀‖ / 2 ≤ ‖σ_τ‖ := residualSquare_norm_ge h4P hστ_mem
    have hrpow_τ := rpow_div_bound hK hκ h16K hστ_ge hb_ge hw0_pos
    have hστ_b : ‖σ_τ - b‖ = (1 - τ) * ℓ := by
      rw [norm_sub_rev]
      have : b - σ_τ = ((1 - τ : ℝ) : ℂ) * (b - a) := by
        dsimp [σ_τ]; push_cast; ring
      rw [this, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hτ.2), hba_norm]
    rw [hστ_b] at hrpow_τ
    have hexp_τ : Real.exp (-(23 / 32 * |(Δ : ℝ)| * ℓ * (1 - τ))) * (Real.rpow ‖σ_τ‖ κ * Real.rpow ‖b‖ (-κ)) ≤
        Real.exp (-(19 / 32) * ℓ * (1 - τ)) := by
      have hprod : Real.exp (-(23 / 32 * |(Δ : ℝ)| * ℓ * (1 - τ))) * (Real.rpow ‖σ_τ‖ κ * Real.rpow ‖b‖ (-κ)) ≤
          Real.exp (-(23 / 32 * |(Δ : ℝ)| * ℓ * (1 - τ))) * Real.exp (|(Δ : ℝ)| * ((1 - τ) * ℓ) / 8) :=
        mul_le_mul_of_nonneg_left hrpow_τ (Real.exp_pos _).le
      have hsum : -(23 / 32 * |(Δ : ℝ)| * ℓ * (1 - τ)) + |(Δ : ℝ)| * ((1 - τ) * ℓ) / 8 =
          -(19 / 32) * |(Δ : ℝ)| * ℓ * (1 - τ) := by ring
      rw [← Real.exp_add, hsum] at hprod
      have hle_decay : -(19 / 32 : ℝ) * |(Δ : ℝ)| * ℓ * (1 - τ) ≤ -(19 / 32 : ℝ) * ℓ * (1 - τ) := by
        have : 1 * ((19 / 32 : ℝ) * ℓ * (1 - τ)) ≤ |(Δ : ℝ)| * ((19 / 32 : ℝ) * ℓ * (1 - τ)) :=
          mul_le_mul_of_nonneg_right hΔ1 (by nlinarith [hτ.1, hτ.2])
        linarith
      exact hprod.trans (Real.exp_le_exp.mpr hle_decay)
    have hF_στ : ‖F σ_τ‖ ≤ M * Real.exp (-(residualSquareDepth w₀ P σ_τ / 4)) + M' := hF σ_τ hστ_mem
    have hdepth_lip := residualSquare_depth_lipschitz (w₀ := w₀) (P := P) (Δ := Δ) (σ := σ) hτ
    have hdepth_le : -(residualSquareDepth w₀ P σ_τ / 4) ≤ -(d / 4) + (1 / 4) * ℓ * (1 - τ) := by
      dsimp [d]
      linarith
    have hexp_depth : Real.exp (-(residualSquareDepth w₀ P σ_τ / 4)) ≤
        Real.exp (-(d / 4)) * Real.exp ((1 / 4) * ℓ * (1 - τ)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr hdepth_le
    have hF_le : ‖F σ_τ‖ ≤ M * (Real.exp (-(d / 4)) * Real.exp ((1 / 4) * ℓ * (1 - τ))) + M' := by
      calc ‖F σ_τ‖ ≤ M * Real.exp (-(residualSquareDepth w₀ P σ_τ / 4)) + M' := hF_στ
        _ ≤ M * (Real.exp (-(d / 4)) * Real.exp ((1 / 4) * ℓ * (1 - τ))) + M' := by
          have := mul_le_mul_of_nonneg_left hexp_depth hM
          linarith
    calc f_int τ
      _ = (Real.exp (-(23 / 32 * |(Δ : ℝ)| * ℓ * (1 - τ))) * (Real.rpow ‖σ_τ‖ κ * Real.rpow ‖b‖ (-κ))) * ‖F σ_τ‖ := by
        dsimp [f_int, σ_τ]; ring
      _ ≤ Real.exp (-(19 / 32) * ℓ * (1 - τ)) * (M * (Real.exp (-(d / 4)) * Real.exp ((1 / 4) * ℓ * (1 - τ))) + M') :=
        mul_le_mul hexp_τ hF_le (norm_nonneg _) (Real.exp_pos _).le
      _ = (M * Real.exp (-(d / 4))) * (Real.exp (-(19 / 32) * ℓ * (1 - τ)) * Real.exp ((1 / 4) * ℓ * (1 - τ))) +
            M' * Real.exp (-(19 / 32) * ℓ * (1 - τ)) := by ring
      _ = (M * Real.exp (-(d / 4))) * Real.exp (-(19 / 32) * ℓ * (1 - τ) + (1 / 4) * ℓ * (1 - τ)) +
            M' * Real.exp (-(19 / 32) * ℓ * (1 - τ)) := by
        have h_prod_exp : Real.exp (-(19 / 32) * ℓ * (1 - τ)) * Real.exp ((1 / 4) * ℓ * (1 - τ)) =
            Real.exp (-(19 / 32) * ℓ * (1 - τ) + (1 / 4) * ℓ * (1 - τ)) := (Real.exp_add _ _).symm
        rw [h_prod_exp]
      _ = (M * Real.exp (-(d / 4))) * Real.exp (-(11 / 32) * ℓ * (1 - τ)) +
            M' * Real.exp (-(19 / 32) * ℓ * (1 - τ)) := by
        have : -(19 / 32 : ℝ) * ℓ * (1 - τ) + (1 / 4 : ℝ) * ℓ * (1 - τ) = -(11 / 32 : ℝ) * ℓ * (1 - τ) := by ring
        rw [this]
      _ = g_int τ := rfl
  have h_mono := intervalIntegral.integral_mono_on zero_le_one hf_int hg_int h_integrand_le
  have hsplit : (∫ τ in (0 : ℝ)..1, g_int τ) =
      (M * Real.exp (-(d / 4))) * (∫ τ in (0 : ℝ)..1, Real.exp (-(11 / 32) * ℓ * (1 - τ))) +
        M' * (∫ τ in (0 : ℝ)..1, Real.exp (-(19 / 32) * ℓ * (1 - τ))) := by
    have h_int1 : IntervalIntegrable (fun τ : ℝ => (M * Real.exp (-(d / 4))) * Real.exp (-(11 / 32) * ℓ * (1 - τ))) volume 0 1 := by
      apply Continuous.intervalIntegrable; fun_prop
    have h_int2 : IntervalIntegrable (fun τ : ℝ => M' * Real.exp (-(19 / 32) * ℓ * (1 - τ))) volume 0 1 := by
      apply Continuous.intervalIntegrable; fun_prop
    change (∫ τ in (0 : ℝ)..1, (fun τ => (M * Real.exp (-(d / 4))) * Real.exp (-(11 / 32) * ℓ * (1 - τ))) τ +
      (fun τ => M' * Real.exp (-(19 / 32) * ℓ * (1 - τ))) τ) = _
    rw [intervalIntegral.integral_add h_int1 h_int2]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hT2_le : Real.rpow ‖b‖ (-κ) * (‖b - a‖ * ∫ τ in (0 : ℝ)..1,
      Real.exp (-(23 / 32 * |(Δ : ℝ)| * |(b - a).re| * (1 - τ))) *
        (Real.rpow ‖a + (τ : ℂ) * (b - a)‖ κ * ‖F (a + (τ : ℂ) * (b - a))‖)) ≤
      3 * (M * Real.exp (-(d / 4)) + M') := by
    rw [hba_norm]
    have hcomm : Real.rpow ‖b‖ (-κ) * (ℓ * ∫ τ in (0 : ℝ)..1,
        Real.exp (-(23 / 32 * |(Δ : ℝ)| * ℓ * (1 - τ))) *
          (Real.rpow ‖a + (τ : ℂ) * (b - a)‖ κ * ‖F (a + (τ : ℂ) * (b - a))‖)) =
        ℓ * ∫ τ in (0 : ℝ)..1, f_int τ := by
      calc Real.rpow ‖b‖ (-κ) * (ℓ * ∫ τ in (0 : ℝ)..1, Real.exp (-(23 / 32 * |(Δ : ℝ)| * ℓ * (1 - τ))) *
              (Real.rpow ‖a + (τ : ℂ) * (b - a)‖ κ * ‖F (a + (τ : ℂ) * (b - a))‖))
        _ = ℓ * (Real.rpow ‖b‖ (-κ) * ∫ τ in (0 : ℝ)..1, Real.exp (-(23 / 32 * |(Δ : ℝ)| * ℓ * (1 - τ))) *
              (Real.rpow ‖a + (τ : ℂ) * (b - a)‖ κ * ‖F (a + (τ : ℂ) * (b - a))‖)) := by ring
        _ = ℓ * ∫ τ in (0 : ℝ)..1, f_int τ := by
          dsimp [f_int]
          rw [← intervalIntegral.integral_const_mul]
    rw [hcomm]
    have hstep1 : ℓ * (∫ τ in (0 : ℝ)..1, f_int τ) ≤ ℓ * (∫ τ in (0 : ℝ)..1, g_int τ) :=
      mul_le_mul_of_nonneg_left h_mono hℓ0
    have hstep2 : ℓ * (∫ τ in (0 : ℝ)..1, g_int τ) ≤ 3 * (M * Real.exp (-(d / 4)) + M') := by
      calc ℓ * (∫ τ in (0 : ℝ)..1, g_int τ)
        _ = (M * Real.exp (-(d / 4))) * (ℓ * ∫ τ in (0 : ℝ)..1, Real.exp (-(11 / 32) * ℓ * (1 - τ))) +
              M' * (ℓ * ∫ τ in (0 : ℝ)..1, Real.exp (-(19 / 32) * ℓ * (1 - τ))) := by
          rw [hsplit]; ring
        _ ≤ (M * Real.exp (-(d / 4))) * (1 / (11 / 32 : ℝ)) + M' * (1 / (19 / 32 : ℝ)) := by
          have h1 := mul_integral_exp_decay_le (c := 11 / 32) (by norm_num) hℓ0
          have h2 := mul_integral_exp_decay_le (c := 19 / 32) (by norm_num) hℓ0
          have hM_nonneg : 0 ≤ M * Real.exp (-(d / 4)) := mul_nonneg hM (Real.exp_pos _).le
          have hs1 := mul_le_mul_of_nonneg_left h1 hM_nonneg
          have hs2 := mul_le_mul_of_nonneg_left h2 hM'
          linarith
        _ ≤ (M * Real.exp (-(d / 4))) * 3 + M' * 3 := by
          have hc1 : (1 : ℝ) / (11 / 32 : ℝ) ≤ 3 := by norm_num
          have hc2 : (1 : ℝ) / (19 / 32 : ℝ) ≤ 3 := by norm_num
          have hM_nonneg : 0 ≤ M * Real.exp (-(d / 4)) := mul_nonneg hM (Real.exp_pos _).le
          have hs1 := mul_le_mul_of_nonneg_left hc1 hM_nonneg
          have hs2 := mul_le_mul_of_nonneg_left hc2 hM'
          linarith
        _ = 3 * (M * Real.exp (-(d / 4)) + M') := by ring
    exact hstep1.trans hstep2
  calc ‖e σ‖ = ‖e b‖ := rfl
    _ ≤ Real.rpow ‖b‖ (-κ) * (Real.exp (-(23 / 32 * |(Δ : ℝ)| * |(b - a).re|)) * (Real.rpow ‖a‖ κ * ‖e a‖)) +
        Real.rpow ‖b‖ (-κ) * (‖b - a‖ * ∫ τ in (0 : ℝ)..1,
          Real.exp (-(23 / 32 * |(Δ : ℝ)| * |(b - a).re| * (1 - τ))) *
            (Real.rpow ‖a + (τ : ℂ) * (b - a)‖ κ * ‖F (a + (τ : ℂ) * (b - a))‖)) := hmul
    _ ≤ B * Real.exp (-(d / 4)) + 3 * (M * Real.exp (-(d / 4)) + M') := add_le_add hT1_le hT2_le
    _ ≤ 3 * ((B + M) * Real.exp (-(d / 4)) + M') := by
      have : 0 ≤ Real.exp (-(d / 4)) := (Real.exp_pos _).le
      have : B * Real.exp (-(d / 4)) ≤ 3 * (B * Real.exp (-(d / 4))) := by
        have : 1 * (B * Real.exp (-(d / 4))) ≤ 3 * (B * Real.exp (-(d / 4))) :=
          mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hB (Real.exp_pos _).le)
        linarith
      linarith
    _ = 3 * ((B + M) * Real.exp (-(residualSquareDepth w₀ P σ / 4)) + M') := rfl


end Hilbert16.AdditiveB
