import Mathlib.Analysis.Calculus.MeanValue
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.HolomorphicProxies.Top.DerivativeControl
import Hilbert16.PackageProofs.HolomorphicProxies.Top.SignedPhase
/-!
# Quantitative distance of a zero from the good contour

The positive barrier at the good contour and a bound on its entire
vertical derivative segment give a common quadratic angular gap.
Source: 02-flags.tex:585–590; 03-separation.tex:413–433.
-/

noncomputable section

namespace Hilbert16.PackageProofs.HolomorphicProxies

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- A derivative bound on the whole segment controls the loss to a zero. -/
theorem good_value_le_derivative_bound_mul_gap {f : ℝ → ℝ} {a v B : ℝ}
    (hav : a ≤ v) (hzero : f v = 0)
    (hderivative : ∀ t ∈ Icc a v, ∃ d, HasDerivAt f d t ∧ ‖d‖ ≤ B) :
    f a ≤ B * (v - a) := by
  have hd (t : ℝ) (ht : t ∈ Icc a v) : HasDerivAt f (deriv f t) t := by
    obtain ⟨d, hd, _⟩ := hderivative t ht
    rwa [hd.deriv]
  have hbound (t : ℝ) (ht : t ∈ Icc a v) : ‖deriv f t‖ ≤ B := by
    obtain ⟨d, hd, hb⟩ := hderivative t ht
    rwa [hd.deriv]
  have h := (convex_Icc a v).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hd t ht).hasDerivWithinAt) hbound ⟨le_rfl, hav⟩ ⟨hav, le_rfl⟩
  rw [hzero, zero_sub, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hav)] at h
  exact (le_abs_self _).trans h

/-- Exponential factors cancel in the mean-value estimate, leaving a
strict gap with any common denominator larger than the resulting constant. -/
theorem quadratic_zero_gap_of_value_bound {f : ℝ → ℝ} {a v q ε r D : ℝ}
    (hav : a ≤ v) (hε : 0 < ε) (hr : 0 < r) (hD : 4 * Real.exp 2 < D)
    (hvalue : Real.exp (q - 1) * ε / (2 * r) ≤ f a) (hzero : f v = 0)
    (hderivative : ∀ t ∈ Icc a v,
      ∃ d, HasDerivAt f d t ∧ ‖d‖ ≤ 2 * Real.exp (q + 1) * r) :
    ε / (D * r ^ 2) < v - a := by
  have hexp : Real.exp (q + 1) = Real.exp (q - 1) * Real.exp 2 := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h := hvalue.trans (good_value_le_derivative_bound_mul_gap hav hzero hderivative)
  rw [hexp] at h
  have hexpPos := Real.exp_pos (q - 1)
  have hcancel : ε / (2 * r) ≤ 2 * Real.exp 2 * r * (v - a) := by
    apply (mul_le_mul_iff_right₀ hexpPos).mp
    convert h using 1 <;> ring
  have hquadratic : ε / (4 * Real.exp 2 * r ^ 2) ≤ v - a := by
    rw [div_le_iff₀ (by positivity)]
    have hmul := (div_le_iff₀ (by positivity : 0 < 2 * r)).mp hcancel
    nlinarith
  have hstrict : ε / (D * r ^ 2) < ε / (4 * Real.exp 2 * r ^ 2) := by
    apply div_lt_div_of_pos_left hε (by positivity)
    exact mul_lt_mul_of_pos_right hD (sq_pos_of_pos hr)
  exact hstrict.trans_le hquadratic

/-- At the original good contour the raw real scale retains its
prescribed cosine margin and its absolute logarithmic error. -/
theorem good_scale_re_lower {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) {sign : Bool} {j : Fin m} {u : ℝ}
    (hu : (geometry.room sign j).start < u) (herror : geometry.error.value u ≤ 1) :
    Real.exp (P.referenceLog j u - 1) * geometry.epsilon j / P.rate j u ≤
      ((geometry.determination sign j).scale j
        (atHeight sign u ((geometry.room sign j).good u))).re := by
  have hz := good_height_mem_band (geometry.room sign j) hu
  have hreal := (abs_le.mp (geometry.angular_real sign j j _ le_rfl hz)).1
  rw [atHeight_re] at hreal
  have hexp := Real.exp_le_exp.mpr (show P.referenceLog j u - 1 ≤
      ((geometry.determination sign j).logarithm j
        (atHeight sign u ((geometry.room sign j).good u))).re by linarith)
  have hcos := geometry.good_equation sign j u hu
  simp only [BandDetermination.scale, Complex.exp_re, hcos]
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right hexp
    (div_pos (geometry.epsilon_positive j) (geometry.rates_positive sign j u hu)).le

end Hilbert16.PackageProofs.HolomorphicProxies
