import Mathlib.Analysis.Complex.Liouville
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # The vertical drift of an ordinary test on its strip

An ordinary test defined on a whole interpolation strip with bounded values has, by the Cauchy estimate, a derivative
bounded by twice the bound over the width on the middle half of the strip. So its value above a real point moves from
the real reference at most linearly in the height there.
Source: `04-calculus.tex:46–52,705–711,747–753`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Metric Hilbert16.Blueprint

variable {n N : ℕ} {b : Space n}

/-- On the middle half of a strip where it is defined and bounded, an ordinary test moves from its real reference at
most linearly in the height. Source: `04-calculus.tex:46–52,705–711,747–753`. -/
theorem OrdinaryTest.drift_of_bounded (O : OrdinaryTest n b N) {width B : ℝ} (w0 : 0 < width)
    (strip : ∀ z : ℂ, |z.im| < width → z ∈ O.domain ∧ ‖O.value z‖ ≤ B)
    (t v : ℝ) (small : |v| ≤ width / 4) :
    ‖O.value ((t : ℂ) + Complex.I * (v : ℂ)) - Blueprint.complexify (O.real_reference t)‖ ≤ (2 * B / width) * |v| := by
  let γ (s : ℝ) : ℂ := (t : ℂ) + Complex.I * ((s * v : ℝ) : ℂ)
  have γim (s : ℝ) : (γ s).im = s * v := by simp [γ]
  -- the derivative is bounded on the middle half of the strip
  have derivBound (c : ℂ) (hc : |c.im| ≤ width / 4) : ‖deriv O.value c‖ ≤ 2 * B / width := by
    have R0 : 0 < width / 2 := half_pos w0
    have inside : closedBall c (width / 2) ⊆ {z : ℂ | |z.im| < width} := by
      intro z hz
      show |z.im| < width
      have h1 : |z.im - c.im| ≤ ‖z - c‖ := by
        rw [← Complex.sub_im]
        exact Complex.abs_im_le_norm _
      have h2 : ‖z - c‖ ≤ width / 2 := by rw [← dist_eq_norm]; exact hz
      have h3 : |z.im| ≤ |z.im - c.im| + |c.im| := by
        have := abs_add_le (z.im - c.im) c.im
        rwa [sub_add_cancel] at this
      linarith
    have diff : DifferentiableOn ℂ O.value (closedBall c (width / 2)) := by
      intro z hz
      have hz' : z ∈ O.domain := (strip z (inside hz)).1
      exact (O.holomorphic z hz').differentiableAt.differentiableWithinAt
    have cont : DiffContOnCl ℂ O.value (ball c (width / 2)) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball c R0.ne']
      exact diff
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le R0 cont
      (fun z hz => (strip z (inside (sphere_subset_closedBall hz))).2)
    calc ‖deriv O.value c‖ ≤ B / (width / 2) := h
      _ = 2 * B / width := by field_simp
  have fits (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : |(γ s).im| ≤ width / 4 := by
    rw [γim, abs_mul, abs_of_nonneg hs.1]
    calc s * |v| ≤ 1 * |v| := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)
      _ ≤ width / 4 := by rw [one_mul]; exact small
  have inStrip (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : γ s ∈ O.domain :=
    (strip (γ s) (by linarith [fits s hs])).1
  let f : ℝ → ComplexSpace n := O.value ∘ γ
  have derivAt (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt f ((Complex.I * (v : ℂ)) • deriv O.value (γ s)) s := by
    have realLine : HasDerivAt (fun r : ℝ => r * v) v s := by
      simpa using (hasDerivAt_id s).mul_const v
    have complexLine := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s realLine
    have curve : HasDerivAt γ (Complex.I * (v : ℂ)) s := by
      have h := (complexLine.const_mul Complex.I).const_add (t : ℂ)
      simpa [γ] using h
    exact HasDerivAt.scomp s ((O.holomorphic _ (inStrip s hs)).differentiableAt.hasDerivAt) curve
  have normDeriv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖deriv f s‖ ≤ (2 * B / width) * |v| := by
    rw [(derivAt s hs).deriv, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_comm]
    exact mul_le_mul_of_nonneg_right (derivBound _ (fits s hs)) (abs_nonneg _)
  have change := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (derivAt s hs).differentiableAt) normDeriv (convex_Icc (0 : ℝ) 1)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have atZero : γ 0 = (t : ℂ) := by simp [γ]
  have atOne : γ 1 = (t : ℂ) + Complex.I * (v : ℂ) := by simp [γ]
  have agreement := O.real_agreement t (atZero ▸ inStrip 0 (left_mem_Icc.2 zero_le_one))
  have e : f 1 - f 0 = O.value ((t : ℂ) + Complex.I * (v : ℂ)) - Blueprint.complexify (O.real_reference t) := by
    simp only [f, Function.comp_apply, atZero, atOne, agreement]
    rfl
  rw [e, sub_zero, norm_one, mul_one] at change
  exact change

/-- On the middle half of its strip an ordinary test moves from its real reference at most linearly in the height.
Source: `04-calculus.tex:46–52,705–711,747–753`. -/
theorem OrdinaryTest.drift_of_strip (O : OrdinaryTest n b N) {width B : ℝ} (w0 : 0 < width)
    (domain : O.domain = interpolationStrip width) (bounded : ∀ z ∈ interpolationStrip width, ‖O.value z‖ ≤ B)
    (t v : ℝ) (small : |v| ≤ width / 4) :
    ‖O.value ((t : ℂ) + Complex.I * (v : ℂ)) - Blueprint.complexify (O.real_reference t)‖ ≤ (2 * B / width) * |v| :=
  OrdinaryTest.drift_of_bounded O w0 (fun z hz => ⟨by rw [domain]; exact hz, bounded z hz⟩) t v small

#print axioms OrdinaryTest.drift_of_bounded
#print axioms OrdinaryTest.drift_of_strip

end Hilbert16.CleanRoom
