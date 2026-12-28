import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.SectorDefs
/-!
# An exponential over a power of a linear factor off an annular sector
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Complex

/- Proof sketch. Put `G w := exp ((V + exp w) * L) * ((V + exp w + v) ^ k)⁻¹ * exp w` on the closed rectangle
`[log r₀, log R] × [θ₁, θ₂]`. There `V + exp w ≠ -v` (write `exp (x + y I) = e^x exp (y I)` with `e^x ∈ [r₀, R]`,
`Real.exp_log`, and use `hoff`), so `G` is differentiable on the rectangle and the boundary form, which is
`sectorBoundaryIntegral` (`•` is `*`), vanishes by `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`. -/
/-- An exponential over a power of a linear factor has sector boundary integral zero when the pole lies off the
closed annular sector. -/
theorem sectorBoundaryIntegral_exp_mul_inv_pow_of_offSector (L v V : ℂ) {r₀ R θ₁ θ₂ : ℝ} (k : ℕ)
    (hr₀ : 0 < r₀) (hR : r₀ ≤ R) (hθ : θ₁ ≤ θ₂) (hoff : OffSector V r₀ R θ₁ θ₂ (-v)) :
    sectorBoundaryIntegral (fun s => exp (s * L) * ((s + v) ^ k)⁻¹) V r₀ R θ₁ θ₂ = 0 := by
  have hoff' : ∀ ρ ∈ Set.Icc r₀ R, ∀ θ ∈ Set.Icc θ₁ θ₂,
      -v ≠ V + (ρ : ℂ) * exp ((θ : ℂ) * I) := hoff
  -- The denominator `V + exp w + v` does not vanish on the rectangle `[log r₀, log R] × [θ₁, θ₂]`.
  have hne : ∀ x y : ℝ, Real.log r₀ ≤ x → x ≤ Real.log R → θ₁ ≤ y → y ≤ θ₂ →
      V + exp ((x : ℂ) + (y : ℂ) * I) + v ≠ 0 := by
    intro x y hx₁ hx₂ hy₁ hy₂ h
    have hρ : Real.exp x ∈ Set.Icc r₀ R := by
      refine ⟨?_, ?_⟩
      · calc r₀ = Real.exp (Real.log r₀) := (Real.exp_log hr₀).symm
          _ ≤ Real.exp x := Real.exp_le_exp.mpr hx₁
      · calc Real.exp x ≤ Real.exp (Real.log R) := Real.exp_le_exp.mpr hx₂
          _ = R := Real.exp_log (lt_of_lt_of_le hr₀ hR)
    apply hoff' (Real.exp x) hρ y ⟨hy₁, hy₂⟩
    rw [Complex.exp_add, ← Complex.ofReal_exp] at h
    linear_combination -h
  have hlog : Real.log r₀ ≤ Real.log R := Real.log_le_log hr₀ hR
  -- The integrand `w ↦ f (V + exp w) * exp w` is differentiable at every point of the rectangle.
  have hdiff : ∀ w ∈ Complex.reProdIm (Set.uIcc (Real.log r₀) (Real.log R)) (Set.uIcc θ₁ θ₂),
      DifferentiableAt ℂ (fun u : ℂ => exp ((V + exp u) * L) * ((V + exp u + v) ^ k)⁻¹ * exp u) w := by
    intro w hw
    rw [Complex.mem_reProdIm, Set.uIcc_of_le hlog, Set.uIcc_of_le hθ] at hw
    have hn : V + exp w + v ≠ 0 := by
      have h0 := hne w.re w.im hw.1.1 hw.1.2 hw.2.1 hw.2.2
      rwa [Complex.re_add_im] at h0
    have hpow : (V + exp w + v) ^ k ≠ 0 := pow_ne_zero k hn
    have hB : DifferentiableAt ℂ (fun u : ℂ => V + exp u + v) w := by fun_prop
    have hC : DifferentiableAt ℂ (fun u : ℂ => ((V + exp u + v) ^ k)⁻¹) w := (hB.pow k).inv hpow
    have hL : DifferentiableAt ℂ (fun u : ℂ => exp ((V + exp u) * L)) w := by fun_prop
    have hE : DifferentiableAt ℂ (fun u : ℂ => exp u) w := by fun_prop
    exact (hL.mul hC).mul hE
  have hG : DifferentiableOn ℂ (fun u : ℂ => exp ((V + exp u) * L) * ((V + exp u + v) ^ k)⁻¹ * exp u)
      (Complex.reProdIm (Set.uIcc (Real.log r₀) (Real.log R)) (Set.uIcc θ₁ θ₂)) :=
    fun w hw => (hdiff w hw).differentiableWithinAt
  have key := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (fun u : ℂ => exp ((V + exp u) * L) * ((V + exp u + v) ^ k)⁻¹ * exp u)
    ⟨Real.log r₀, θ₁⟩ ⟨Real.log R, θ₂⟩ hG
  simp only [smul_eq_mul] at key
  unfold sectorBoundaryIntegral
  exact key

end Hilbert16.MixedLayers
