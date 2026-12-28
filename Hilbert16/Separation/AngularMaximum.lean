import Hilbert16.Separation.ExponentialBarrier
import Hilbert16.Separation.Maximum
/-!
Angular margins and the bounded maximum principle for the two exponential
barriers in the weighted maximum estimate of §3, lines 855–886.
The same angular enlargement accommodates the upper and lower half-domains
and the final full-domain barrier.
-/

open Set Complex

namespace Hilbert16.Separation

/-- The half-domain rates between one and two and full-domain rates between zero
and one have a common positive enlargement of their angular ranges. -/
theorem exists_common_angular_margin {a b : ℝ}
    (ha : 1 < a) (ha2 : a < 2) (hb : 0 < b) (hb1 : b < 1) :
    ∃ δ : ℝ, 0 < δ ∧ a * (Real.pi / 4 + δ) < Real.pi / 2 ∧
      b * (Real.pi / 2 + δ) < Real.pi / 2 := by
  have ha0 : 0 < a := by linarith
  have hgapA : 0 < Real.pi / 2 - a * (Real.pi / 4) := by
    nlinarith [Real.pi_pos]
  have hgapB : 0 < Real.pi / 2 - b * (Real.pi / 2) := by
    nlinarith [Real.pi_pos]
  let δ := min ((Real.pi / 2 - a * (Real.pi / 4)) / (2 * a))
    ((Real.pi / 2 - b * (Real.pi / 2)) / (2 * b))
  have hδ : 0 < δ := lt_min (div_pos hgapA (by positivity))
    (div_pos hgapB (by positivity))
  have hδa : δ * (2 * a) ≤ Real.pi / 2 - a * (Real.pi / 4) :=
    (le_div_iff₀ (by positivity : 0 < 2 * a)).mp (min_le_left _ _)
  have hδb : δ * (2 * b) ≤ Real.pi / 2 - b * (Real.pi / 2) :=
    (le_div_iff₀ (by positivity : 0 < 2 * b)).mp (min_le_right _ _)
  exact ⟨δ, hδ, by nlinarith, by nlinarith⟩

/-- Centering the enlarged upper half-range at π/4 bounds the barrier angle. -/
theorem upper_half_barrier_angle {a δ Y : ℝ}
    (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hY0 : 0 ≤ Y) (hY : Y ≤ Real.pi / 2 + δ) :
    |a * (Y - Real.pi / 4)| ≤ a * (Real.pi / 4 + δ) := by
  rw [abs_mul, abs_of_nonneg ha]
  gcongr
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Centering the enlarged lower half-range at −π/4 gives the same angle bound. -/
theorem lower_half_barrier_angle {a δ Y : ℝ}
    (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hY : -(Real.pi / 2 + δ) ≤ Y) (hY0 : Y ≤ 0) :
    |a * (Y + Real.pi / 4)| ≤ a * (Real.pi / 4 + δ) := by
  rw [abs_mul, abs_of_nonneg ha]
  gcongr
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A bounded holomorphic function in a coordinate with a positive coercive
exponential barrier obeys the boundary bound independently of its preliminary bound. -/
theorem norm_le_of_bounded_in_coordinate
    {U : Set ℂ} {f φ : ℂ → ℂ} {a center θ C M : ℝ}
    (hf : DiffContOnCl ℂ f U) (hφ : DiffContOnCl ℂ φ U)
    (ha : 0 < a) (hθ : θ < Real.pi / 2) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hangle : ∀ w ∈ closure U, |a * ((φ w).im - center)| ≤ θ)
    (hproper : ∀ T : ℝ, ∃ R : ℝ,
      ∀ w ∈ closure U, R ≤ ‖w‖ → T ≤ (φ w).re)
    (hbound : ∀ w ∈ closure U, ‖f w‖ ≤ M)
    (hfront : ∀ w ∈ frontier U, ‖f w‖ ≤ C)
    {z : ℂ} (hz : z ∈ U) : ‖f z‖ ≤ C := by
  let p : ℂ → ℂ := fun w => exponentialBarrier a center (φ w)
  have hp : DiffContOnCl ℂ p U :=
    Complex.differentiable_exp.comp_diffContOnCl
      ((hφ.sub_const ((center : ℂ) * I)).const_smul (a : ℂ))
  have hc : 0 < Real.cos θ :=
    (exponentialBarrier_re_lower hθ (hangle z (subset_closure hz))).2
  have hpos : ∀ w ∈ closure U, 0 ≤ (p w).re := by
    intro w hw
    exact (mul_pos hc (Real.exp_pos _)).le.trans
      (exponentialBarrier_re_lower hθ (hangle w hw)).1
  have hproperp : ∀ T : ℝ, ∃ R : ℝ,
      ∀ w ∈ closure U, R ≤ ‖w‖ → T ≤ (p w).re := by
    exact exponentialBarrier_comp_coercive ha
      ((abs_nonneg _).trans (hangle z (subset_closure hz))) hθ hangle hproper
  exact norm_le_of_bounded_of_holomorphic_barrier hf hp hC hM hbound hfront
    hpos hproperp hz

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_common_angular_margin
#print axioms Hilbert16.Separation.upper_half_barrier_angle
#print axioms Hilbert16.Separation.lower_half_barrier_angle
#print axioms Hilbert16.Separation.norm_le_of_bounded_in_coordinate
