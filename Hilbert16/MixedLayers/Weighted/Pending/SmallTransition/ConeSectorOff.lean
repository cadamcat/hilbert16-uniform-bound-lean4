import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.SectorDefs
/-!
# Points off a cone lie off its annular sector
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Complex

/- Proof sketch. As in `ConeSector.lean`: put `t := w / u` (`Im t > 0`, `φ := arg t ∈ (0, π)`). If `x u + y w = ρ exp (θ I)`
with `ρ ∈ [r₀, R]`, `r₀ > 0`, `θ ∈ [arg u, arg u + φ]`, then `s := x + y t = (ρ / ‖u‖) exp ((θ - arg u) I)` has angle
`α ∈ [0, φ]`; `y = Im s / Im t ≥ 0` (`sin α ≥ 0`) and `x = Im (conj s * t) / Im t ≥ 0` (`sin (φ - α) ≥ 0`),
contradicting `x < 0 ∨ y < 0`. -/
/-- A point `V + x u + y w` with a negative coordinate lies off the closed annular sector between the angles `arg u`
and `arg u + arg (w / u)`. -/
theorem offSector_of_not_cone (V u w : ℂ) (huw : 0 < (starRingEnd ℂ u * w).im) {x y r₀ R : ℝ} (hr₀ : 0 < r₀)
    (hxy : x < 0 ∨ y < 0) :
    OffSector V r₀ R (arg u) (arg u + arg (w / u)) (V + ((x : ℂ) * u + (y : ℂ) * w)) := by
  have hu : u ≠ 0 := by
    rintro rfl
    simp at huw
  set t : ℂ := w / u with ht
  have hw : u * t = w := by
    rw [ht]
    field_simp
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  -- Im t > 0, from Im (conj u * w) = normSq u * Im t
  have hti : 0 < t.im := by
    have h1 : starRingEnd ℂ u * w = ((Complex.normSq u : ℝ) : ℂ) * t := by
      rw [← hw, Complex.normSq_eq_conj_mul_self]
      ring
    rw [h1] at huw
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at huw
    have hN : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu
    nlinarith
  unfold OffSector
  intro ρ hρ θ hθ heq
  have hz : (x : ℂ) * u + (y : ℂ) * w = (ρ : ℂ) * exp ((θ : ℂ) * I) := add_left_cancel heq
  obtain ⟨hρ1, _⟩ := hρ
  have hρpos : 0 < ρ := lt_of_lt_of_le hr₀ hρ1
  obtain ⟨hθ1, hθ2⟩ := hθ
  obtain ⟨α, rfl⟩ : ∃ α : ℝ, θ = arg u + α := ⟨θ - arg u, by ring⟩
  have hα0 : 0 ≤ α := by linarith
  have hαφ : α ≤ arg t := by linarith
  have hφπ : arg t ≤ Real.pi := arg_le_pi t
  -- polar form: ‖u‖ * (x + y t) = ρ * exp (α I), since u = ‖u‖ exp (arg u I)
  have key : ((‖u‖ : ℝ) : ℂ) * ((x : ℂ) + (y : ℂ) * t) = (ρ : ℂ) * exp ((α : ℂ) * I) := by
    apply mul_left_cancel₀ (exp_ne_zero ((arg u : ℂ) * I))
    have hθe : ((arg u + α : ℝ) : ℂ) * I = (arg u : ℂ) * I + (α : ℂ) * I := by
      push_cast
      ring
    calc exp ((arg u : ℂ) * I) * (((‖u‖ : ℝ) : ℂ) * ((x : ℂ) + (y : ℂ) * t))
        = (((‖u‖ : ℝ) : ℂ) * exp ((arg u : ℂ) * I)) * ((x : ℂ) + (y : ℂ) * t) := by ring
      _ = u * ((x : ℂ) + (y : ℂ) * t) := by rw [norm_mul_exp_arg_mul_I]
      _ = (x : ℂ) * u + (y : ℂ) * w := by linear_combination (y : ℂ) * hw
      _ = (ρ : ℂ) * exp (((arg u + α : ℝ) : ℂ) * I) := hz
      _ = exp ((arg u : ℂ) * I) * ((ρ : ℂ) * exp ((α : ℂ) * I)) := by
          rw [hθe, exp_add]
          ring
  -- real and imaginary parts of the polar form
  have hre : ‖u‖ * (x + y * t.re) = ρ * Real.cos α := by
    have h := congrArg Complex.re key
    simp [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re] at h
    linarith
  have him : ‖u‖ * (y * t.im) = ρ * Real.sin α := by
    have h := congrArg Complex.im key
    simp [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_im] at h
    linarith
  have hsφ : ‖t‖ * Real.sin (arg t) = t.im := norm_mul_sin_arg t
  have hcφ : ‖t‖ * Real.cos (arg t) = t.re := norm_mul_cos_arg t
  have hsα : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 (hαφ.trans hφπ)
  have hsφα : 0 ≤ Real.sin (arg t - α) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  -- y t.im = ρ sin α / ‖u‖ ≥ 0 and t.im > 0
  have hy0 : 0 ≤ y := by
    have h1 : 0 ≤ y * t.im := by nlinarith [mul_nonneg hρpos.le hsα]
    nlinarith
  -- x t.im = ρ ‖t‖ sin (arg t - α) / ‖u‖ ≥ 0
  have hxti : ‖u‖ * (x * t.im) = ρ * (‖t‖ * Real.sin (arg t - α)) := by
    rw [Real.sin_sub]
    linear_combination t.im * hre - t.re * him - ρ * Real.cos α * hsφ + ρ * Real.sin α * hcφ
  have hx0 : 0 ≤ x := by
    have h1 : 0 ≤ ‖u‖ * (x * t.im) := by
      rw [hxti]
      exact mul_nonneg hρpos.le (mul_nonneg (norm_nonneg _) hsφα)
    have h2 : 0 ≤ x * t.im := by nlinarith
    nlinarith
  rcases hxy with h | h
  · linarith
  · linarith

end Hilbert16.MixedLayers
