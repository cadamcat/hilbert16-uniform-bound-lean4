import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.TargetFamiliesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# The ordinary window from slow strips

If the ordinary values of a controlled terminal family converge to `t` at the anchors and, from
every fixed distance before the anchors, have complex derivatives at most `slope q → 0` on a strip
of fixed width, then they tend to `t` uniformly on every fixed window about the anchors inside the
closed terminal domains, whose heights tend to zero there.
Source: 03-separation.tex:1148–1166,1410–1427; 04-calculus.tex:704–790.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}


private theorem convex_strip_halfplane (x0 width : ℝ) :
    Convex ℝ {w : ℂ | x0 ≤ w.re ∧ |w.im| < width} := by
  have h1 : Convex ℝ (Complex.reLm ⁻¹' (Ici x0)) :=
    (convex_Ici x0).linear_preimage Complex.reLm
  have h2 : Convex ℝ (Complex.imLm ⁻¹' (Ioo (-width) width)) :=
    (convex_Ioo (-width) width).linear_preimage Complex.imLm
  have heq : {w : ℂ | x0 ≤ w.re ∧ |w.im| < width} =
      Complex.reLm ⁻¹' (Ici x0) ∩ Complex.imLm ⁻¹' (Ioo (-width) width) := by
    ext w
    simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Ioo,
      Complex.reLm_coe, Complex.imLm_coe, abs_lt]
    rfl
  rw [heq]
  exact h1.inter h2

private theorem norm_sub_real_le (z : ℂ) (x : ℝ) :
    ‖z - (x : ℂ)‖ ≤ |z.re - x| + |z.im| := by
  have h := Complex.norm_le_abs_re_add_abs_im (z - (x : ℂ))
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
    sub_zero] at h
  exact h

/-- Convergence at the anchors and slow strips give the ordinary window.
Source: 03-separation.tex:1148–1166,1410–1427; 04-calculus.tex:704–790. -/
theorem terminal_ordinary_window_of_eventual_strip {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
    (T : ControlledTerminalFamily V p ell a last) (t : Space n)
    (room : (fun j => (t j : ℂ)) ∈ T.ordinaryCompact)
    (heights : ∀ q z, z ∈ closure (T.domain q) → |z.im| ≤ T.bound ^ 2 * Real.exp (-z.re))
    (anchor_limit : Tendsto (fun q => (T.isolated q).next.test.ordinary.value (T.anchor q : ℂ))
      atTop (𝓝 (fun j => (t j : ℂ))))
    (strip : ∀ r : ℝ, 0 < r → ∃ (width : ℝ) (slope : ℕ → ℝ), 0 < width ∧
      Tendsto slope atTop (𝓝 0) ∧ ∀ᶠ q in atTop, ∀ z : ℂ, T.anchor q - r ≤ z.re → |z.im| < width →
        DifferentiableAt ℂ (T.isolated q).next.test.ordinary.value z ∧
          ‖deriv (T.isolated q).next.test.ordinary.value z‖ ≤ slope q) :
    TerminalOrdinaryWindow T t := by
  refine ⟨room, fun r ε hr hε => ?_⟩
  obtain ⟨width, slope, hwidth, hslope_zero, hstrip⟩ := strip r hr
  have hε2 : 0 < ε / 2 := half_pos hε
  have h_anchors : Tendsto (fun q => T.anchor q - r) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-r) T.anchors_far
  have h_exp_lim : Tendsto (fun q => T.bound ^ 2 * Real.exp (-(T.anchor q - r))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun q => Real.exp (-(T.anchor q - r))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp h_anchors
    have h2 := h1.const_mul (T.bound ^ 2)
    simpa only [mul_zero] using h2
  have h_ev1 : ∀ᶠ q in atTop, T.bound ^ 2 * Real.exp (-(T.anchor q - r)) < width :=
    h_exp_lim.eventually (Iio_mem_nhds hwidth)
  have h_slope_abs : Tendsto (fun q => |slope q|) atTop (𝓝 0) := by
    have h := (continuous_abs.tendsto 0).comp hslope_zero
    rw [abs_zero] at h
    exact h
  have h_slope_lim : Tendsto (fun q => |slope q| * (r + width)) atTop (𝓝 0) := by
    have h := h_slope_abs.mul_const (r + width)
    simpa only [zero_mul] using h
  have h_ev2 : ∀ᶠ q in atTop, |slope q| * (r + width) < ε / 2 :=
    h_slope_lim.eventually (Iio_mem_nhds hε2)
  have h_anc_norm : Tendsto (fun q => ‖(T.isolated q).next.test.ordinary.value (T.anchor q : ℂ) - (fun j => (t j : ℂ))‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp anchor_limit
  have h_ev3 : ∀ᶠ q in atTop, ‖(T.isolated q).next.test.ordinary.value (T.anchor q : ℂ) - (fun j => (t j : ℂ))‖ < ε / 2 :=
    h_anc_norm.eventually (Iio_mem_nhds hε2)
  filter_upwards [h_ev1, h_ev2, h_ev3, hstrip] with q hq_exp hq_slope hq_anc onStrip z hz hz_re
  have hz_re_ge : T.anchor q - r ≤ z.re := by
    have := (abs_le.mp hz_re).1
    linarith
  have hz_exp_le : Real.exp (-z.re) ≤ Real.exp (-(T.anchor q - r)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hz_im_bound : |z.im| ≤ T.bound ^ 2 * Real.exp (-(T.anchor q - r)) := by
    have h_height := heights q z hz
    have h_mul := mul_le_mul_of_nonneg_left hz_exp_le (sq_nonneg T.bound)
    exact h_height.trans h_mul
  have hz_im_lt : |z.im| < width := hz_im_bound.trans_lt hq_exp
  set U := {w : ℂ | T.anchor q - r ≤ w.re ∧ |w.im| < width}
  have hU_conv : Convex ℝ U := convex_strip_halfplane (T.anchor q - r) width
  have hx_mem : (T.anchor q : ℂ) ∈ U := by
    refine ⟨by simp only [Complex.ofReal_re]; linarith, ?_⟩
    simp only [Complex.ofReal_im, abs_zero]
    exact hwidth
  have hz_mem : z ∈ U := ⟨hz_re_ge, hz_im_lt⟩
  have hdiff : ∀ w ∈ U, DifferentiableAt ℂ (T.isolated q).next.test.ordinary.value w :=
    fun w hw => (onStrip w hw.1 hw.2).1
  have hderiv : ∀ w ∈ U, ‖deriv (T.isolated q).next.test.ordinary.value w‖ ≤ slope q :=
    fun w hw => (onStrip w hw.1 hw.2).2
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hderiv hU_conv hx_mem hz_mem
  have hdist : ‖z - (T.anchor q : ℂ)‖ ≤ r + width := by
    have hnorm := norm_sub_real_le z (T.anchor q)
    linarith [hz_re, hz_im_lt.le]
  have h0 : 0 ≤ slope q := by
    have hx_re : T.anchor q - r ≤ (T.anchor q : ℂ).re := by simp only [Complex.ofReal_re]; linarith
    have hx_im : |(T.anchor q : ℂ).im| < width := by simp only [Complex.ofReal_im, abs_zero]; exact hwidth
    have hx_strip := (onStrip (T.anchor q : ℂ) hx_re hx_im).2
    exact (norm_nonneg _).trans hx_strip
  have h_prod : slope q * ‖z - (T.anchor q : ℂ)‖ ≤ |slope q| * (r + width) := by
    rw [abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left hdist h0
  have h_step1 : ‖(T.isolated q).next.test.ordinary.value z - (T.isolated q).next.test.ordinary.value (T.anchor q : ℂ)‖ < ε / 2 :=
    hmvt.trans_lt (h_prod.trans_lt hq_slope)
  have h_total : ‖(T.isolated q).next.test.ordinary.value z - (fun j => (t j : ℂ))‖ ≤
      ‖(T.isolated q).next.test.ordinary.value z - (T.isolated q).next.test.ordinary.value (T.anchor q : ℂ)‖ +
      ‖(T.isolated q).next.test.ordinary.value (T.anchor q : ℂ) - (fun j => (t j : ℂ))‖ := by
    have := norm_add_le
      ((T.isolated q).next.test.ordinary.value z - (T.isolated q).next.test.ordinary.value (T.anchor q : ℂ))
      ((T.isolated q).next.test.ordinary.value (T.anchor q : ℂ) - (fun j => (t j : ℂ)))
    simpa only [sub_add_sub_cancel] using this
  exact h_total.trans_lt (by linarith [h_step1, hq_anc])

/-- Convergence at the anchors and slow strips give the ordinary window.
Source: 03-separation.tex:1148–1166,1410–1427; 04-calculus.tex:704–790. -/
theorem terminal_ordinary_window_of_strip {D : PacketData C} {V : PacketPathSupply C D}
    {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
    (T : ControlledTerminalFamily V p ell a last) (t : Space n)
    (room : (fun j => (t j : ℂ)) ∈ T.ordinaryCompact)
    (heights : ∀ q z, z ∈ closure (T.domain q) → |z.im| ≤ T.bound ^ 2 * Real.exp (-z.re))
    (anchor_limit : Tendsto (fun q => (T.isolated q).next.test.ordinary.value (T.anchor q : ℂ))
      atTop (𝓝 (fun j => (t j : ℂ))))
    (strip : ∀ r : ℝ, 0 < r → ∃ (width : ℝ) (slope : ℕ → ℝ), 0 < width ∧
      Tendsto slope atTop (𝓝 0) ∧ ∀ q (z : ℂ), T.anchor q - r ≤ z.re → |z.im| < width →
        DifferentiableAt ℂ (T.isolated q).next.test.ordinary.value z ∧
          ‖deriv (T.isolated q).next.test.ordinary.value z‖ ≤ slope q) :
    TerminalOrdinaryWindow T t := by
  apply terminal_ordinary_window_of_eventual_strip T t room heights anchor_limit
  intro r hr
  obtain ⟨width, slope, hw, hs, h⟩ := strip r hr
  exact ⟨width, slope, hw, hs, Eventually.of_forall h⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
