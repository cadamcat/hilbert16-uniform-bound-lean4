import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Exp
/-! # Variation of constants with a decaying linear part -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Complex
open scoped Topology ComplexConjugate

private lemma sub_le_div_two_mul_sub_sq (u v : ℝ) (hv : 0 < v) :
    u - v ≤ (u ^ 2 - v ^ 2) / (2 * v) := by
  rw [le_div_iff₀ (by positivity)]
  have : 0 ≤ (u - v) ^ 2 := sq_nonneg (u - v)
  linarith

private lemma norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

private lemma conj_mul_re (z w : ℂ) : (conj z * w).re = z.re * w.re + z.im * w.im := by
  simp [mul_re]

private lemma hasDerivAt_norm_sq {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * (conj (f x) * f').re) x := by
  have hre : HasDerivAt (fun s => (f s).re) f'.re x :=
    reCLM.hasFDerivAt.comp_hasDerivAt x hf
  have him : HasDerivAt (fun s => (f s).im) f'.im x :=
    imCLM.hasFDerivAt.comp_hasDerivAt x hf
  have hre2 : HasDerivAt (fun s => (f s).re * (f s).re) (2 * (f x).re * f'.re) x := by
    have h := hre.mul hre
    convert h using 1
    ring
  have him2 : HasDerivAt (fun s => (f s).im * (f s).im) (2 * (f x).im * f'.im) x := by
    have h := him.mul him
    convert h using 1
    ring
  have hsum : HasDerivAt (fun s => (f s).re * (f s).re + (f s).im * (f s).im)
      (2 * (conj (f x) * f').re) x := by
    have h := hre2.add him2
    rw [conj_mul_re]
    convert h using 1
    ring
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards with s
  rw [norm_sq_eq, sq, sq]

private lemma conj_mul_re_le (f_x F_x m_x : ℂ) (K β κ : ℝ)
    (hre : m_x.re + K ≤ -κ)
    (hle : ‖F_x - m_x * f_x‖ ≤ K * ‖f_x‖ + β) :
    (conj f_x * F_x).re ≤ -κ * ‖f_x‖ ^ 2 + β * ‖f_x‖ := by
  have hsplit : conj f_x * F_x = m_x * (conj f_x * f_x) + conj f_x * (F_x - m_x * f_x) := by
    calc conj f_x * F_x = conj f_x * (m_x * f_x + (F_x - m_x * f_x)) := by ring
    _ = m_x * (conj f_x * f_x) + conj f_x * (F_x - m_x * f_x) := by ring
  rw [hsplit, add_re, conj_mul']
  have h1 : (m_x * (‖f_x‖ ^ 2 : ℂ)).re = m_x.re * ‖f_x‖ ^ 2 := by
    rw [← ofReal_pow, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  rw [h1]
  have h2 : (conj f_x * (F_x - m_x * f_x)).re ≤ ‖f_x‖ * (K * ‖f_x‖ + β) := by
    calc (conj f_x * (F_x - m_x * f_x)).re
      _ ≤ ‖conj f_x * (F_x - m_x * f_x)‖ := re_le_norm _
      _ = ‖conj f_x‖ * ‖F_x - m_x * f_x‖ := norm_mul _ _
      _ = ‖f_x‖ * ‖F_x - m_x * f_x‖ := by rw [norm_conj]
      _ ≤ ‖f_x‖ * (K * ‖f_x‖ + β) := by gcongr
  calc m_x.re * ‖f_x‖ ^ 2 + (conj f_x * (F_x - m_x * f_x)).re
    _ ≤ m_x.re * ‖f_x‖ ^ 2 + (K * ‖f_x‖ ^ 2 + β * ‖f_x‖) := by linarith
    _ = (m_x.re + K) * ‖f_x‖ ^ 2 + β * ‖f_x‖ := by ring
    _ ≤ -κ * ‖f_x‖ ^ 2 + β * ‖f_x‖ := by
      have : 0 ≤ ‖f_x‖ ^ 2 := sq_nonneg _
      nlinarith

private lemma slope_norm_zero {f : ℝ → ℂ} {F_x : ℂ} {x : ℝ} (hf : HasDerivAt f F_x x)
    (hfx : f x = 0) {r : ℝ} (hr : ‖F_x‖ < r) :
    ∀ᶠ z in 𝓝[>] x, (z - x)⁻¹ * (‖f z‖ - ‖f x‖) < r := by
  have ht : Tendsto (slope f x) (𝓝[>] x) (𝓝 F_x) :=
    hf.tendsto_slope.mono_left (nhdsWithin_mono x (fun z (hz : x < z) => ne_of_gt hz))
  have ht_norm : Tendsto (fun z => ‖slope f x z‖) (𝓝[>] x) (𝓝 ‖F_x‖) :=
    continuous_norm.continuousAt.tendsto.comp ht
  have hev : ∀ᶠ z in 𝓝[>] x, ‖slope f x z‖ < r :=
    ht_norm.eventually (gt_mem_nhds hr)
  filter_upwards [hev, self_mem_nhdsWithin] with z hz hzx
  have hpos : 0 < z - x := sub_pos.mpr hzx
  have hnorm : ‖slope f x z‖ = (z - x)⁻¹ * (‖f z‖ - ‖f x‖) := by
    dsimp [slope]
    rw [hfx, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, norm_zero, sub_zero]
  rwa [hnorm] at hz

private lemma slope_norm_pos {f : ℝ → ℂ} {F_x : ℂ} {x : ℝ} (hf : HasDerivAt f F_x x)
    (hfx : 0 < ‖f x‖) {r : ℝ} (hr : (conj (f x) * F_x).re / ‖f x‖ < r) :
    ∀ᶠ z in 𝓝[>] x, (z - x)⁻¹ * (‖f z‖ - ‖f x‖) < r := by
  have hd : HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * (conj (f x) * F_x).re) x :=
    hasDerivAt_norm_sq hf
  have ht : Tendsto (slope (fun s => ‖f s‖ ^ 2) x) (𝓝[>] x) (𝓝 (2 * (conj (f x) * F_x).re)) :=
    hd.tendsto_slope.mono_left (nhdsWithin_mono x (fun z (hz : x < z) => ne_of_gt hz))
  have ht2 : Tendsto (fun z => (2 * ‖f x‖)⁻¹ * slope (fun s => ‖f s‖ ^ 2) x z) (𝓝[>] x)
      (𝓝 ((2 * ‖f x‖)⁻¹ * (2 * (conj (f x) * F_x).re))) :=
    tendsto_const_nhds.mul ht
  have hlim : (2 * ‖f x‖)⁻¹ * (2 * (conj (f x) * F_x).re) = (conj (f x) * F_x).re / ‖f x‖ := by
    have : 2 * ‖f x‖ ≠ 0 := by positivity
    calc (2 * ‖f x‖)⁻¹ * (2 * (conj (f x) * F_x).re)
      _ = (2 * (conj (f x) * F_x).re) / (2 * ‖f x‖) := by ring
      _ = (conj (f x) * F_x).re / ‖f x‖ := mul_div_mul_left _ _ two_ne_zero
  rw [hlim] at ht2
  have hev : ∀ᶠ z in 𝓝[>] x, (2 * ‖f x‖)⁻¹ * slope (fun s => ‖f s‖ ^ 2) x z < r :=
    ht2.eventually (gt_mem_nhds hr)
  filter_upwards [hev, self_mem_nhdsWithin] with z hz hzx
  have hpos : 0 < z - x := sub_pos.mpr hzx
  have hle : ‖f z‖ - ‖f x‖ ≤ (‖f z‖ ^ 2 - ‖f x‖ ^ 2) / (2 * ‖f x‖) :=
    sub_le_div_two_mul_sub_sq ‖f z‖ ‖f x‖ hfx
  have hle2 : (z - x)⁻¹ * (‖f z‖ - ‖f x‖) ≤ (2 * ‖f x‖)⁻¹ * slope (fun s => ‖f s‖ ^ 2) x z := by
    dsimp [slope]
    calc (z - x)⁻¹ * (‖f z‖ - ‖f x‖)
      _ ≤ (z - x)⁻¹ * ((‖f z‖ ^ 2 - ‖f x‖ ^ 2) / (2 * ‖f x‖)) := by
        exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt hpos))
      _ = (2 * ‖f x‖)⁻¹ * ((z - x)⁻¹ * (‖f z‖ ^ 2 - ‖f x‖ ^ 2)) := by ring
  exact hle2.trans_lt hz

private lemma gronwallBound_eval_le (δ β κ x : ℝ) (hβ : 0 ≤ β) (hκ : 0 < κ) :
    gronwallBound δ (-κ) β x ≤ δ * Real.exp (-(κ * x)) + β / κ := by
  have hK : -κ ≠ 0 := neg_ne_zero.mpr (ne_of_gt hκ)
  rw [gronwallBound_of_K_ne_0 hK]
  dsimp
  have hneg : -κ * x = -(κ * x) := by ring
  rw [hneg]
  have h1 : β / -κ * (Real.exp (-(κ * x)) - 1) = (β / κ) * (1 - Real.exp (-(κ * x))) := by
    rw [div_neg]
    ring
  rw [h1]
  have h2 : 1 - Real.exp (-(κ * x)) ≤ 1 := by
    have : 0 < Real.exp (-(κ * x)) := Real.exp_pos _
    linarith
  have h3 : 0 ≤ β / κ := div_nonneg hβ (le_of_lt hκ)
  have h4 : (β / κ) * (1 - Real.exp (-(κ * x))) ≤ β / κ := by
    calc (β / κ) * (1 - Real.exp (-(κ * x)))
      _ ≤ (β / κ) * 1 := mul_le_mul_of_nonneg_left h2 h3
      _ = β / κ := mul_one _
  linarith

/- Proof sketch. With `u s = ‖f s‖`, at points where `f s ≠ 0` the right derivative of `u` is
`Re (conj (f s) F s) / ‖f s‖ ≤ (Re (m s) + K) u s + β ≤ -κ u s + β`; where `f s = 0` the
right upper derivative is at most `‖F s‖ ≤ β`. Hence `u` satisfies the hypothesis of
`le_gronwallBound_of_liminf_deriv_right_le` with rate `-κ` and slack `β`
(continuity of `u` from `hf`; no continuity of `m` is needed), and `gronwallBound ‖f a‖ (-κ) β (b - a)
= ‖f a‖ exp (-κ (b - a)) + (β / κ) (1 - exp (-κ (b - a))) ≤ ‖f a‖ exp (-κ (b-a)) + β / κ`.
Alternatively: `g s = exp (κ (s - a)) ‖f s‖` and a direct comparison argument. -/
/-- If `f' - m f` is at most `K |f| + β` and `Re m + K ≤ -κ < 0`, then `|f|`
decays like `exp (-κ s)` up to the forcing level `β / κ`. -/
theorem norm_le_of_deriv_sub_mul_le_add {f F m : ℝ → ℂ} {a b K β κ : ℝ} (hab : a ≤ b)
    (hK : 0 ≤ K) (hβ : 0 ≤ β) (hκ : 0 < κ) (hf : ∀ s ∈ Icc a b, HasDerivAt f (F s) s)
    (hre : ∀ s ∈ Icc a b, (m s).re + K ≤ -κ)
    (hle : ∀ s ∈ Icc a b, ‖F s - m s * f s‖ ≤ K * ‖f s‖ + β) :
    ‖f b‖ ≤ ‖f a‖ * Real.exp (-(κ * (b - a))) + β / κ := by
  have _ := hK
  have hcont : ContinuousOn (fun s => ‖f s‖) (Icc a b) := by
    have hf_cont : ContinuousOn f (Icc a b) := fun s hs => (hf s hs).continuousAt.continuousWithinAt
    exact continuous_norm.comp_continuousOn hf_cont
  have hbound : ∀ x ∈ Ico a b, (-κ * ‖f x‖ + β) ≤ (-κ) * ‖f x‖ + β := fun _ _ => le_rfl
  have hderiv_bound : ∀ x ∈ Ico a b, ∀ r, (-κ * ‖f x‖ + β) < r →
      ∃ᶠ z in 𝓝[>] x, (z - x)⁻¹ * (‖f z‖ - ‖f x‖) < r := by
    intro x hx r hr
    have hx_icc : x ∈ Icc a b := Ico_subset_Icc_self hx
    have hderiv : HasDerivAt f (F x) x := hf x hx_icc
    by_cases h0 : ‖f x‖ = 0
    · have hfx0 : f x = 0 := norm_eq_zero.mp h0
      have hFx_le : ‖F x‖ ≤ β := by
        have := hle x hx_icc
        rw [hfx0, mul_zero, sub_zero, norm_zero, mul_zero, zero_add] at this
        exact this
      have hr' : ‖F x‖ < r := by
        calc ‖F x‖ ≤ β := hFx_le
        _ = -κ * ‖f x‖ + β := by rw [h0]; ring
        _ < r := hr
      exact (slope_norm_zero hderiv hfx0 hr').frequently
    · have hpos : 0 < ‖f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hle_re := conj_mul_re_le (f x) (F x) (m x) K β κ (hre x hx_icc) (hle x hx_icc)
      have hr' : (conj (f x) * F x).re / ‖f x‖ < r := by
        calc (conj (f x) * F x).re / ‖f x‖
          _ ≤ (-κ * ‖f x‖ ^ 2 + β * ‖f x‖) / ‖f x‖ := by
            exact (div_le_div_iff_of_pos_right hpos).mpr hle_re
          _ = ((-κ * ‖f x‖ + β) * ‖f x‖) / ‖f x‖ := by ring
          _ = -κ * ‖f x‖ + β := mul_div_cancel_right₀ _ (ne_of_gt hpos)
          _ < r := hr
      exact (slope_norm_pos hderiv hpos hr').frequently
  have hgron := le_gronwallBound_of_liminf_deriv_right_le hcont hderiv_bound le_rfl hbound
  have hb_mem : b ∈ Icc a b := right_mem_Icc.mpr hab
  have hb_le := hgron b hb_mem
  have heval := gronwallBound_eval_le ‖f a‖ β κ (b - a) hβ hκ
  exact hb_le.trans heval

end Hilbert16.AdditiveA
