import Hilbert16.MixedLayers.Pending.CircleExpInvPow
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.SectorDefs
/-!
# The residue of an exponential over a power of a linear factor in an annular sector
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Complex

/-- A circle integral about `V` of radius `ρ > 0` is `i` times the integral over one period of the logarithmic-polar
parametrisation `y ↦ f (V + exp (log ρ + y i)) * exp (log ρ + y i)`, starting at any angle `a`. -/
private theorem sectorPole_circleIntegral_eq_logPolar (f : ℂ → ℂ) (V : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (a : ℝ) :
    (∮ z in C(V, ρ), f z) =
      I * ∫ y : ℝ in a..a + 2 * Real.pi,
        f (V + exp ((Real.log ρ : ℂ) + (y : ℂ) * I)) * exp ((Real.log ρ : ℂ) + (y : ℂ) * I) := by
  have hexp : ∀ y : ℝ, exp ((Real.log ρ : ℂ) + (y : ℂ) * I) = (ρ : ℂ) * exp ((y : ℂ) * I) := by
    intro y
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ]
  have hexpP : ∀ w : ℂ, exp (w + 2 * Real.pi * I) = exp w := fun w => Complex.exp_periodic w
  have hper : Function.Periodic
      (fun y : ℝ => f (V + exp ((Real.log ρ : ℂ) + (y : ℂ) * I)) * exp ((Real.log ρ : ℂ) + (y : ℂ) * I))
      (2 * Real.pi) := by
    intro y
    have h : (Real.log ρ : ℂ) + ((y + 2 * Real.pi : ℝ) : ℂ) * I =
        ((Real.log ρ : ℂ) + (y : ℂ) * I) + 2 * Real.pi * I := by
      push_cast
      ring
    simp only [h, hexpP]
  have hint := hper.intervalIntegral_add_eq a 0
  simp only [zero_add] at hint
  have hcirc : (∮ z in C(V, ρ), f z) = ∫ y : ℝ in (0 : ℝ)..2 * Real.pi,
      I * (f (V + exp ((Real.log ρ : ℂ) + (y : ℂ) * I)) * exp ((Real.log ρ : ℂ) + (y : ℂ) * I)) := by
    unfold circleIntegral
    apply intervalIntegral.integral_congr
    intro t _
    simp only [deriv_circleMap, circleMap, hexp, smul_eq_mul, zero_add]
    ring
  rw [hcirc, intervalIntegral.integral_const_mul, hint]

/-- The exponential over a power of a linear factor is differentiable away from its pole. -/
private theorem sectorPole_differentiableAt_pow (L v z : ℂ) (k : ℕ) (hz : z + v ≠ 0) :
    DifferentiableAt ℂ (fun z : ℂ => exp (z * L) * ((z + v) ^ k)⁻¹) z := by
  have hA : DifferentiableAt ℂ (fun z : ℂ => z + v) z := by fun_prop
  have hB : DifferentiableAt ℂ (fun z : ℂ => ((z + v) ^ k)⁻¹) z :=
    (hA.pow k).inv (pow_ne_zero k hz)
  have hC : DifferentiableAt ℂ (fun z : ℂ => exp (z * L)) z := by fun_prop
  exact hC.mul hB

/-- The integrand `w ↦ f (V + exp w) * exp w` of the logarithmic-polar form is differentiable away from its pole. -/
private theorem sectorPole_differentiableAt_logPolar (L v V : ℂ) (k : ℕ) (w : ℂ) (hw : V + exp w + v ≠ 0) :
    DifferentiableAt ℂ (fun w : ℂ => exp ((V + exp w) * L) * ((V + exp w + v) ^ k)⁻¹ * exp w) w := by
  have hf := sectorPole_differentiableAt_pow L v (V + exp w) k hw
  have hg : DifferentiableAt ℂ (fun w : ℂ => V + exp w) w := by fun_prop
  have he : DifferentiableAt ℂ (fun w : ℂ => exp w) w := by fun_prop
  exact (hf.comp w hg).mul he

/-- On a vertical line where the pole is never attained, the logarithmic-polar integrand is continuous. -/
private theorem sectorPole_continuous_logPolar (L v V : ℂ) (k : ℕ) (x : ℝ)
    (hx : ∀ y : ℝ, V + exp ((x : ℂ) + (y : ℂ) * I) + v ≠ 0) :
    Continuous (fun y : ℝ => exp ((V + exp ((x : ℂ) + (y : ℂ) * I)) * L) *
      ((V + exp ((x : ℂ) + (y : ℂ) * I) + v) ^ k)⁻¹ * exp ((x : ℂ) + (y : ℂ) * I)) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  have hd := sectorPole_differentiableAt_logPolar L v V k ((x : ℂ) + (y : ℂ) * I) (hx y)
  have hline : Continuous fun y : ℝ => (x : ℂ) + (y : ℂ) * I := by fun_prop
  have hline' : ContinuousAt (fun y : ℝ => (x : ℂ) + (y : ℂ) * I) y := hline.continuousAt
  exact ContinuousAt.comp
    (g := fun w : ℂ => exp ((V + exp w) * L) * ((V + exp w + v) ^ k)⁻¹ * exp w)
    (f := fun y : ℝ => (x : ℂ) + (y : ℂ) * I) hd.continuousAt hline'

/-- The sector boundary integral is additive in the angular interval, given continuity of the two vertical sides. -/
private theorem sectorPole_sbi_add (f : ℂ → ℂ) (V : ℂ) (r₀ R a b c : ℝ)
    (hl : Continuous fun y : ℝ =>
      f (V + exp ((Real.log r₀ : ℂ) + (y : ℂ) * I)) * exp ((Real.log r₀ : ℂ) + (y : ℂ) * I))
    (hr : Continuous fun y : ℝ =>
      f (V + exp ((Real.log R : ℂ) + (y : ℂ) * I)) * exp ((Real.log R : ℂ) + (y : ℂ) * I)) :
    sectorBoundaryIntegral f V r₀ R a c =
      sectorBoundaryIntegral f V r₀ R a b + sectorBoundaryIntegral f V r₀ R b c := by
  unfold sectorBoundaryIntegral
  have hL := intervalIntegral.integral_add_adjacent_intervals
    (hl.intervalIntegrable (μ := MeasureTheory.volume) a b)
    (hl.intervalIntegrable (μ := MeasureTheory.volume) b c)
  have hR := intervalIntegral.integral_add_adjacent_intervals
    (hr.intervalIntegrable (μ := MeasureTheory.volume) a b)
    (hr.intervalIntegrable (μ := MeasureTheory.volume) b c)
  linear_combination (-I) * hR + I * hL

/-- Shifting the angle by a full period leaves the bottom side of the sector boundary unchanged. -/
private theorem sectorPole_integral_shift (f : ℂ → ℂ) (V : ℂ) (x₀ x₁ a : ℝ) :
    (∫ x : ℝ in x₀..x₁,
        f (V + exp ((x : ℂ) + ((a + 2 * Real.pi : ℝ) : ℂ) * I)) *
          exp ((x : ℂ) + ((a + 2 * Real.pi : ℝ) : ℂ) * I)) =
      ∫ x : ℝ in x₀..x₁, f (V + exp ((x : ℂ) + (a : ℂ) * I)) * exp ((x : ℂ) + (a : ℂ) * I) := by
  have hexpP : ∀ w : ℂ, exp (w + 2 * Real.pi * I) = exp w := fun w => Complex.exp_periodic w
  apply intervalIntegral.integral_congr
  intro x _
  have h : (x : ℂ) + ((a + 2 * Real.pi : ℝ) : ℂ) * I = ((x : ℂ) + (a : ℂ) * I) + 2 * Real.pi * I := by
    push_cast
    ring
  simp only [h, hexpP]

/- Proof sketch. Put `G w := exp ((V + exp w) * L) * ((V + exp w + v) ^ k)⁻¹ * exp w`, `x₀ = log r₀`, `x₁ = log R`.
(1) Off the sector (`hoff`): `V + exp w ≠ -v` on the closed rectangle `[x₀, x₁] × [θ₁, θ₂]` (write `exp (x + y I) =
e^x exp (y I)`, `e^x ∈ [r₀, R]`), so `G` is differentiable there and the integral is `0` by
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn` (`sectorBoundaryIntegral` is that boundary form, `•` = `*`).
(2) In the sector (`hin`, `-v = V + ρ exp (θ I)`, `ρ ∈ (r₀, R)`, `θ ∈ (θ₁, θ₂)`): the boundary form over
`[x₀, x₁] × [θ₁, θ₁ + 2π]` is the sum of the forms over `[θ₁, θ₂]` and `[θ₂, θ₁ + 2π]` (the two integrals along
`y = θ₂` cancel; `intervalIntegral.integral_add_adjacent_intervals` on the vertical sides). On the full strip the two
horizontal integrals agree (`G (w + 2π I) = G w`) and the vertical ones are the circle integrals: `I * ∫ y in θ₁..θ₁+2π,
G (log ρ' + y I) = ∮ z in C(V, ρ'), exp (z L) ((z + v) ^ k)⁻¹` (`circleIntegral`, `circleMap V ρ' y = V + exp (log ρ' +
y I)`, `deriv (circleMap V ρ') y = I * (circleMap V ρ' y - V)`; shift the period with
`Function.Periodic.intervalIntegral_add_eq`). The circle of radius `R` gives `2π I L^(k-1) e^(-vL) / (k-1)!` by
`circleIntegral_exp_mul_inv_pow` (`‖V + v‖ = ρ < R`); the circle of radius `r₀` gives `0` (the integrand is
differentiable on `closedBall V r₀` since `‖V + v‖ = ρ > r₀`; `circleIntegral_eq_zero_of_differentiable_on_off_countable`
or `DifferentiableOn.circleIntegral_sub_inv_smul`-style lemmas). The form over `[θ₂, θ₁ + 2π]` is `0` by (1): the pole
is not on that closed piece because `exp (θ I) = exp (θ' I)` forces `θ' - θ ∈ 2π ℤ`, impossible for
`θ' - θ ∈ (0, 2π)` (`Complex.exp_eq_exp_iff_exists_int`). -/
/-- An exponential over a power of a linear factor has sector boundary integral `2π i` times its residue when the
pole lies in the open annular sector. -/
theorem sectorBoundaryIntegral_exp_mul_inv_pow_of_inSector (L v V : ℂ) {r₀ R θ₁ θ₂ : ℝ} (k : ℕ) (hk : 1 ≤ k)
    (hr₀ : 0 < r₀) (hθ : θ₁ < θ₂) (hθ₂ : θ₂ < θ₁ + 2 * Real.pi) (hin : InSector V r₀ R θ₁ θ₂ (-v)) :
    sectorBoundaryIntegral (fun s => exp (s * L) * ((s + v) ^ k)⁻¹) V r₀ R θ₁ θ₂ =
      2 * Real.pi * I * (L ^ (k - 1) * exp (-v * L) / ((k - 1).factorial : ℂ)) := by
  obtain ⟨ρ, ⟨hr₀ρ, hρR⟩, θ, ⟨hθ₁, hθ₂'⟩, hpole⟩ := hin
  have hρ : 0 < ρ := lt_trans hr₀ hr₀ρ
  have hRpos : 0 < R := lt_trans hρ hρR
  -- the pole `-v` lies on the circle of radius `ρ` about `V`
  have hVv : ‖V + v‖ = ρ := by
    have h : V + v = -((ρ : ℂ) * exp ((θ : ℂ) * I)) := by
      linear_combination (-1 : ℂ) * hpole
    rw [h, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  -- a zero of `V + exp w + v` forces `Re w = log ρ`
  have hnorm : ∀ w : ℂ, V + exp w + v = 0 → Real.exp w.re = ρ := by
    intro w hw
    rw [← Complex.norm_exp, show exp w = -(V + v) by linear_combination hw, norm_neg, hVv]
  -- a zero of `V + exp w + v` forces `Im w ≡ θ (mod 2π)`
  have hpoleim : ∀ w : ℂ, V + exp w + v = 0 → ∃ n : ℤ, w.im = θ + n * (2 * Real.pi) := by
    intro w hw
    have h1 : exp w = (ρ : ℂ) * exp ((θ : ℂ) * I) := by
      linear_combination hw + hpole
    have hρc : (ρ : ℂ) = exp ((Real.log ρ : ℂ)) := by
      rw [← Complex.ofReal_exp, Real.exp_log hρ]
    have h2 : exp w = exp ((Real.log ρ : ℂ) + (θ : ℂ) * I) := by
      rw [Complex.exp_add, ← hρc]
      exact h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h2
    refine ⟨n, ?_⟩
    rw [hn]
    simp
  -- the two vertical sides avoid the pole
  have hvert₀ : ∀ y : ℝ, V + exp ((Real.log r₀ : ℂ) + (y : ℂ) * I) + v ≠ 0 := by
    intro y h0
    have h := hnorm _ h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero] at h
    rw [Real.exp_log hr₀] at h
    linarith
  have hvert₁ : ∀ y : ℝ, V + exp ((Real.log R : ℂ) + (y : ℂ) * I) + v ≠ 0 := by
    intro y h0
    have h := hnorm _ h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero] at h
    rw [Real.exp_log hRpos] at h
    linarith
  have hl := sectorPole_continuous_logPolar L v V k (Real.log r₀) hvert₀
  have hr := sectorPole_continuous_logPolar L v V k (Real.log R) hvert₁
  -- the top rectangle `[log r₀, log R] × [θ₂, θ₁ + 2π]` contains no pole
  have hfree : ∀ w : ℂ, w.im ∈ Set.uIcc θ₂ (θ₁ + 2 * Real.pi) → V + exp w + v ≠ 0 := by
    intro w hw h0
    rw [Set.uIcc_of_le hθ₂.le] at hw
    obtain ⟨hw1, hw2⟩ := hw
    obtain ⟨n, hn⟩ := hpoleim w h0
    have hpi := Real.pi_pos
    have hn1 : (0 : ℝ) < n := by nlinarith
    have hn2 : (n : ℝ) < 1 := by nlinarith
    have h1 : (0 : ℤ) < n := by exact_mod_cast hn1
    have h2 : n < 1 := by exact_mod_cast hn2
    omega
  -- Cauchy's theorem on the top rectangle: its boundary integral vanishes
  have hcauchy : sectorBoundaryIntegral (fun s => exp (s * L) * ((s + v) ^ k)⁻¹) V r₀ R θ₂
      (θ₁ + 2 * Real.pi) = 0 := by
    unfold sectorBoundaryIntegral
    have hD : DifferentiableOn ℂ
        (fun w : ℂ => exp ((V + exp w) * L) * ((V + exp w + v) ^ k)⁻¹ * exp w)
        (Complex.reProdIm (Set.uIcc (Real.log r₀) (Real.log R)) (Set.uIcc θ₂ (θ₁ + 2 * Real.pi))) := by
      intro w hw
      exact (sectorPole_differentiableAt_logPolar L v V k w
        (hfree w (Complex.mem_reProdIm.mp hw).2)).differentiableWithinAt
    have key := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (fun w : ℂ => exp ((V + exp w) * L) * ((V + exp w + v) ^ k)⁻¹ * exp w)
      ⟨Real.log r₀, θ₂⟩ ⟨Real.log R, θ₁ + 2 * Real.pi⟩ hD
    simp only [smul_eq_mul] at key ⊢
    linear_combination key
  -- additivity: the full strip is the sum of the sector and the top rectangle
  have hadd := sectorPole_sbi_add (fun s => exp (s * L) * ((s + v) ^ k)⁻¹) V r₀ R θ₁ θ₂
    (θ₁ + 2 * Real.pi) hl hr
  -- the full strip is the difference of the two circle integrals
  have hstrip : sectorBoundaryIntegral (fun s => exp (s * L) * ((s + v) ^ k)⁻¹) V r₀ R θ₁
      (θ₁ + 2 * Real.pi) =
      (∮ z in C(V, R), exp (z * L) * ((z + v) ^ k)⁻¹) -
        ∮ z in C(V, r₀), exp (z * L) * ((z + v) ^ k)⁻¹ := by
    have hcR := sectorPole_circleIntegral_eq_logPolar (fun s => exp (s * L) * ((s + v) ^ k)⁻¹) V hRpos θ₁
    have hcr := sectorPole_circleIntegral_eq_logPolar (fun s => exp (s * L) * ((s + v) ^ k)⁻¹) V hr₀ θ₁
    have hH := sectorPole_integral_shift (fun s => exp (s * L) * ((s + v) ^ k)⁻¹) V (Real.log r₀)
      (Real.log R) θ₁
    unfold sectorBoundaryIntegral
    simp only at hcR hcr hH ⊢
    linear_combination (-1 : ℂ) * hH - hcR + hcr
  -- the circle of radius `r₀` misses the pole, so its integral vanishes
  have hr0 : (∮ z in C(V, r₀), exp (z * L) * ((z + v) ^ k)⁻¹) = 0 := by
    have hne : ∀ z : ℂ, ‖z - V‖ < ρ → z + v ≠ 0 := by
      intro z hz h0
      have h1 : z - V = -(V + v) := by linear_combination h0
      rw [h1, norm_neg, hVv] at hz
      exact lt_irrefl _ hz
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr₀.le
      Set.countable_empty ?_ ?_
    · intro z hz
      have hz' : ‖z - V‖ < ρ := by
        have := Metric.mem_closedBall.mp hz
        rw [dist_eq_norm] at this
        linarith
      exact (sectorPole_differentiableAt_pow L v z k (hne z hz')).continuousAt.continuousWithinAt
    · intro z hz
      have hz' : ‖z - V‖ < ρ := by
        have := Metric.mem_ball.mp hz.1
        rw [dist_eq_norm] at this
        linarith
      exact sectorPole_differentiableAt_pow L v z k (hne z hz')
  -- the outer circle carries the residue
  have hRc : (∮ z in C(V, R), exp (z * L) * ((z + v) ^ k)⁻¹) =
      2 * Real.pi * I * (L ^ (k - 1) * exp (-v * L) / ((k - 1).factorial : ℂ)) :=
    circleIntegral_exp_mul_inv_pow L V v (ρ := R) k hk (by rw [hVv]; exact hρR)
  linear_combination (-1 : ℂ) * hadd - hcauchy + hstrip + hRc - hr0

end Hilbert16.MixedLayers
