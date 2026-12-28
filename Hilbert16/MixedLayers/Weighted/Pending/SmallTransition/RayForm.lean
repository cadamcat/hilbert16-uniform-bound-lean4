import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.RayDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.SectorDefs
/-!
# The sector boundary integral as rays and arcs
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Complex

/-- `exp (log ρ + y I) = ρ * exp (y I)` for `0 < ρ`. -/
private lemma exp_log_add_mul_I (ρ : ℝ) (hρ : 0 < ρ) (y : ℝ) :
    Complex.exp ((Real.log ρ : ℂ) + (y : ℂ) * Complex.I) =
      (ρ : ℂ) * Complex.exp ((y : ℂ) * Complex.I) := by
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ]

/-- The change of variables `ρ = exp x` for a continuous complex-valued integrand. -/
private lemma integral_exp_mul_of_continuous (g : ℝ → ℂ) (hg : Continuous g) (a b : ℝ) :
    (∫ x : ℝ in a..b, (Real.exp x : ℂ) * g (Real.exp x)) =
      ∫ ρ : ℝ in Real.exp a..Real.exp b, g ρ := by
  have hG : ∀ u : ℝ, HasDerivAt (fun u : ℝ => ∫ ρ : ℝ in Real.exp a..u, g ρ) (g u) u := by
    intro u
    exact intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter MeasureTheory.volume (nhds u)) hg.continuousAt
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => ∫ ρ : ℝ in Real.exp a..Real.exp x, g ρ)
        ((Real.exp x : ℂ) * g (Real.exp x)) x := by
    intro x _
    simpa [Complex.real_smul, Function.comp_def] using
      (hG (Real.exp x)).scomp x (Real.hasDerivAt_exp x)
  have hint : IntervalIntegrable (fun x : ℝ => (Real.exp x : ℂ) * g (Real.exp x))
      MeasureTheory.volume a b :=
    ((Complex.continuous_ofReal.comp Real.continuous_exp).mul
      (hg.comp Real.continuous_exp)).intervalIntegrable a b
  simpa [intervalIntegral.integral_same] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- The change of variables `ρ = exp x` over `[log r₀, log R]`, the integrand being continuous only
on `[r₀, R]`. -/
private lemma integral_exp_mul {r₀ R : ℝ} (hr₀ : 0 < r₀) (hR : r₀ ≤ R) (g : ℝ → ℂ)
    (hg : ContinuousOn g (Set.Icc r₀ R)) :
    (∫ x : ℝ in Real.log r₀..Real.log R, (Real.exp x : ℂ) * g (Real.exp x)) =
      ∫ ρ : ℝ in r₀..R, g ρ := by
  have hRpos : 0 < R := lt_of_lt_of_le hr₀ hR
  have hlog : Real.log r₀ ≤ Real.log R := Real.log_le_log hr₀ hR
  have hmem : ∀ ρ : ℝ, max r₀ (min ρ R) ∈ Set.Icc r₀ R :=
    fun ρ => ⟨le_max_left _ _, max_le hR (min_le_right _ _)⟩
  have hcont : Continuous (fun ρ : ℝ => g (max r₀ (min ρ R))) :=
    hg.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hmem
  have hval : ∀ ρ ∈ Set.Icc r₀ R, g (max r₀ (min ρ R)) = g ρ := by
    intro ρ hρ
    rw [min_eq_left hρ.2, max_eq_right hρ.1]
  have h1 : (∫ ρ : ℝ in r₀..R, g (max r₀ (min ρ R))) = ∫ ρ : ℝ in r₀..R, g ρ := by
    refine intervalIntegral.integral_congr ?_
    intro ρ hρ
    exact hval ρ (by rwa [Set.uIcc_of_le hR] at hρ)
  have hexp_mem : ∀ x ∈ Set.Icc (Real.log r₀) (Real.log R), Real.exp x ∈ Set.Icc r₀ R := by
    intro x hx
    exact ⟨by simpa [Real.exp_log hr₀] using Real.exp_le_exp.mpr hx.1,
      by simpa [Real.exp_log hRpos] using Real.exp_le_exp.mpr hx.2⟩
  have h2 : (∫ x : ℝ in Real.log r₀..Real.log R,
        (Real.exp x : ℂ) * g (max r₀ (min (Real.exp x) R))) =
      ∫ x : ℝ in Real.log r₀..Real.log R, (Real.exp x : ℂ) * g (Real.exp x) := by
    refine intervalIntegral.integral_congr ?_
    intro x hx
    dsimp only
    rw [hval _ (hexp_mem x (by rwa [Set.uIcc_of_le hlog] at hx))]
  have h3 := integral_exp_mul_of_continuous (fun ρ : ℝ => g (max r₀ (min ρ R))) hcont
    (Real.log r₀) (Real.log R)
  rw [Real.exp_log hr₀, Real.exp_log hRpos] at h3
  rw [← h2, h3, h1]

/-- One horizontal side of the boundary of an annular sector, in logarithmic polar coordinates,
is the ray integral along the corresponding edge. -/
private lemma integral_ray (f : ℂ → ℂ) (V : ℂ) (θ : ℝ) {r₀ R : ℝ} (hr₀ : 0 < r₀) (hR : r₀ ≤ R)
    (hc : ContinuousOn (fun ρ : ℝ => f (V + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (Set.Icc r₀ R)) :
    (∫ x : ℝ in Real.log r₀..Real.log R,
        f (V + Complex.exp ((x : ℂ) + (θ : ℂ) * Complex.I)) *
          Complex.exp ((x : ℂ) + (θ : ℂ) * Complex.I)) =
      sectorRay f V (Complex.exp ((θ : ℂ) * Complex.I)) r₀ R := by
  have hcont : ContinuousOn
      (fun ρ : ℝ => f (V + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        Complex.exp ((θ : ℂ) * Complex.I)) (Set.Icc r₀ R) :=
    hc.mul continuous_const.continuousOn
  unfold sectorRay
  rw [← integral_exp_mul hr₀ hR _ hcont]
  refine intervalIntegral.integral_congr ?_
  intro x _
  dsimp only
  rw [Complex.exp_add, ← Complex.ofReal_exp]
  ring

/-- One vertical side of the boundary of an annular sector, in logarithmic polar coordinates,
is the arc integral at the corresponding radius. -/
private lemma integral_arc (f : ℂ → ℂ) (V : ℂ) (θ₁ θ₂ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    (∫ y : ℝ in θ₁..θ₂,
        f (V + Complex.exp ((Real.log ρ : ℂ) + (y : ℂ) * Complex.I)) *
          Complex.exp ((Real.log ρ : ℂ) + (y : ℂ) * Complex.I)) =
      sectorArc f V ρ θ₁ θ₂ := by
  unfold sectorArc
  refine intervalIntegral.integral_congr ?_
  intro y _
  dsimp only
  rw [exp_log_add_mul_I ρ hρ y]

/- Proof sketch. Unfold `sectorBoundaryIntegral`. Arcs: for `0 < ρ`, `exp ((Real.log ρ : ℂ) + y I) =
(ρ : ℂ) * exp (y I)` (`Complex.exp_add`, `Complex.ofReal_log`/`Complex.exp_log` with `ρ ≠ 0`, or
`← Complex.ofReal_exp`, `Real.exp_log`), so each arc term is `sectorArc` (`intervalIntegral.integral_congr`). Rays:
`exp ((x : ℂ) + θ I) = (Real.exp x : ℂ) * exp (θ I)`, and the substitution `ρ = Real.exp x` turns
`∫ x in log r₀..log R, g (Real.exp x) * Real.exp x` into `∫ ρ in r₀..R, g ρ` for the continuous
`g ρ := f (V + ρ exp (θ I)) * exp (θ I)` (`intervalIntegral.integral_comp_mul_deriv` with `Real.hasDerivAt_exp`,
`Real.continuous_exp`, then `Real.exp_log`; the image of `[log r₀, log R]` under `exp` is `[r₀, R]` and `g` is continuous
there by `hc₁`/`hc₂`, which is what `integral_comp_mul_deriv'`-type lemmas need: use the version with
`ContinuousOn g (Real.exp '' uIcc ..)` or extend `g` continuously, e.g. by `ContinuousOn.comp` with a projection
`Set.projIcc`). -/
/-- The boundary integral of an annular sector is the ray integral along the first edge, minus the ray integral along
the second edge, plus `I` times the outer arc integral, minus `I` times the inner arc integral, for an integrand that is
continuous along both edges. -/
theorem sectorBoundaryIntegral_eq_rays (f : ℂ → ℂ) (V : ℂ) {r₀ R θ₁ θ₂ : ℝ} (hr₀ : 0 < r₀) (hR : r₀ ≤ R)
    (hc₁ : ContinuousOn (fun ρ : ℝ => f (V + (ρ : ℂ) * exp ((θ₁ : ℂ) * I))) (Set.Icc r₀ R))
    (hc₂ : ContinuousOn (fun ρ : ℝ => f (V + (ρ : ℂ) * exp ((θ₂ : ℂ) * I))) (Set.Icc r₀ R)) :
    sectorBoundaryIntegral f V r₀ R θ₁ θ₂ =
      sectorRay f V (exp ((θ₁ : ℂ) * I)) r₀ R - sectorRay f V (exp ((θ₂ : ℂ) * I)) r₀ R +
        I * sectorArc f V R θ₁ θ₂ - I * sectorArc f V r₀ θ₁ θ₂ := by
  have hRpos : 0 < R := lt_of_lt_of_le hr₀ hR
  unfold sectorBoundaryIntegral
  rw [integral_ray f V θ₁ hr₀ hR hc₁, integral_ray f V θ₂ hr₀ hR hc₂,
    integral_arc f V θ₁ θ₂ hRpos, integral_arc f V θ₁ θ₂ hr₀]

end Hilbert16.MixedLayers
