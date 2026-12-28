import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionCostValues
import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionMultiplicity
import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionOutsideProduct
import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionResiduePolynomial
import Hilbert16.Blueprint.Elimination.MixedConvolution.NormalizedCircleIntegral
import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.MixedLayers.Pending.CircleExpInvPow
import Hilbert16.MixedLayers.Pending.ConvolutionContour
import Hilbert16.MixedLayers.Pending.NormalizedCircle
import Hilbert16.MixedLayers.Pending.PartialFractionCoeff
import Hilbert16.MixedLayers.Pending.PartialFractions
/-!
# The separated residue formula
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Complex Hilbert16.Blueprint.Elimination
open scoped BigOperators

/- Proof sketch. Take `R := 1 + ∑ j, ‖a j‖`, so `‖a j‖ < R` and every factor is nonzero on
the circle `C(0, R)`. By `exponentialConvolution_eq_circleIntegral` and
`normalizedCircleIntegral_eq`, `conv = (2πi)⁻¹ ∮ exp (s L) ∏ (s + a j)⁻¹`. Choose `c` from
`exists_partialFractions`; rewrite the integrand on the circle (`circleIntegral.integral_congr`),
distribute the integral over the finite double sum (`circleIntegral.integral_sum`-style with
`CircleIntegrable` from continuity on the circle, `circleIntegral.integral_const_mul`), and
evaluate each term by `circleIntegral_exp_mul_inv_pow` (center `0`, `‖0 + v‖ < R` since `v` is
some `a j`). This gives `∑ v, ∑ k ∈ Icc 1 m_v, c v k * L ^ (k-1) * exp (-v L) / (k-1)!`.
Factor `exp (-v L)`, reindex `k = l + 1` (`Finset.sum_Icc_succ`-style / `Finset.range` shift),
and replace `c v (l + 1)` by `partialFraction_coeff_eq` (`m - (l + 1) = m - 1 - l`). -/
/-- Separated residue formula: the convolution is the finite sum over distinct
costs of the exact shift times the residue polynomial of its multiplicity.
Source: `08-mixed.tex:326–356,480–485,529–569`. -/
private theorem sum_Icc_one_eq_range {α : Type*} [AddCommMonoid α] (m : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.Icc 1 m, f k = ∑ l ∈ Finset.range m, f (l + 1) := by
  classical
  apply Finset.sum_bij (fun k hk => k - 1)
  · intro k hk
    simp only [Finset.mem_range]
    have hk' := Finset.mem_Icc.mp hk
    omega
  · intro k₁ hk₁ k₂ hk₂ h
    have hk₁' := (Finset.mem_Icc.mp hk₁).1
    have hk₂' := (Finset.mem_Icc.mp hk₂).1
    omega
  · intro l hl
    refine ⟨l + 1, ?_, ?_⟩
    · simp only [Finset.mem_Icc]
      have hl' := Finset.mem_range.mp hl
      omega
    · simp
  · intro k hk
    congr 1
    have hk' := Finset.mem_Icc.mp hk
    omega

theorem exponentialConvolution_separated (r : ℕ) (a : Fin (r + 1) → ℂ) (L : ℂ) :
    exponentialConvolution (List.ofFn a) L =
      ∑ v ∈ convolutionCostValues a, Complex.exp (-v * L) * convolutionResiduePolynomial a v L := by
  classical
  let R : ℝ := 1 + ∑ j : Fin (r + 1), ‖a j‖
  have hnorm (j : Fin (r + 1)) : ‖a j‖ ≤ ∑ i : Fin (r + 1), ‖a i‖ := by
    exact Finset.single_le_sum (fun i hi => norm_nonneg _) (Finset.mem_univ j)
  have hRadius (j : Fin (r + 1)) : ‖a j‖ < R := by
    dsimp [R]
    linarith [hnorm j]
  have hRnonneg : 0 ≤ R := by
    dsimp [R]
    positivity
  have hValueRadius : ∀ v ∈ convolutionCostValues a, ‖v‖ < R := by
    intro v hv
    change v ∈ Finset.univ.image a at hv
    rcases Finset.mem_image.mp hv with ⟨j, -, rfl⟩
    exact hRadius j
  obtain ⟨c, hc⟩ := exists_partialFractions r a
  have hden (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) R) (j : Fin (r + 1)) :
      z + a j ≠ 0 := by
    intro hzero
    have hznorm : ‖z‖ = R := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have heq : a j = -z := by
      apply eq_neg_of_add_eq_zero_left
      simpa [add_comm] using hzero
    have : ‖a j‖ = R := by rw [heq, norm_neg, hznorm]
    linarith [hRadius j]
  let φ : ℂ → ℕ → ℂ → ℂ := fun v k z =>
    Complex.exp (z * L) * (c v k * ((z + v) ^ k)⁻¹)
  have hterm (v : ℂ) (hv : v ∈ convolutionCostValues a) (k : ℕ) :
      CircleIntegrable (φ v k) 0 R := by
    have hdenv (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) R) : z + v ≠ 0 := by
      intro hzero
      have hznorm : ‖z‖ = R := by
        simpa [Metric.mem_sphere, dist_eq_norm] using hz
      have heq : v = -z := by
        apply eq_neg_of_add_eq_zero_left
        simpa [add_comm] using hzero
      have : ‖v‖ = R := by rw [heq, norm_neg, hznorm]
      linarith [hValueRadius v hv]
    have hpow : ContinuousOn (fun z : ℂ => (z + v) ^ k) (Metric.sphere 0 R) := by
      fun_prop
    have hinv : ContinuousOn (fun z : ℂ => ((z + v) ^ k)⁻¹) (Metric.sphere 0 R) :=
      hpow.inv₀ (fun z hz => pow_ne_zero k (hdenv z hz))
    have hexp : ContinuousOn (fun z : ℂ => Complex.exp (z * L)) (Metric.sphere 0 R) := by
      fun_prop
    have hcoef : ContinuousOn (fun z : ℂ => c v k * ((z + v) ^ k)⁻¹)
        (Metric.sphere 0 R) := continuousOn_const.mul hinv
    exact (hexp.mul hcoef).circleIntegrable hRnonneg
  have hinner (v : ℂ) (hv : v ∈ convolutionCostValues a) :
      CircleIntegrable (fun z => ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v), φ v k z) 0 R := by
    rw [← Finset.sum_fn]
    apply CircleIntegrable.sum
    intro k hk
    exact hterm v hv k
  have hsumIntegral :
      (∮ z in C((0 : ℂ), R), ∑ v ∈ convolutionCostValues a,
        ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v), φ v k z) =
      ∑ v ∈ convolutionCostValues a,
        ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
          (∮ z in C((0 : ℂ), R), φ v k z) := by
    rw [circleIntegral.integral_fun_sum
      (f := fun v z => ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v), φ v k z)
      (h := fun v hv => hinner v hv)]
    apply Finset.sum_congr rfl
    intro v hv
    rw [circleIntegral.integral_fun_sum
      (f := fun k z => φ v k z)
      (h := fun k hk => hterm v hv k)]
  have hdecomp :
      Set.EqOn (fun z : ℂ => Complex.exp (z * L) * ∏ j, (z + a j)⁻¹)
        (fun z => ∑ v ∈ convolutionCostValues a,
          ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v), φ v k z)
        (Metric.sphere 0 R) := by
    intro z hz
    dsimp [φ]
    rw [hc z (hden z hz)]
    simp only [Finset.mul_sum]
  have hEval (v : ℂ) (hv : v ∈ convolutionCostValues a)
      (k : ℕ) (hk : k ∈ Finset.Icc 1 (convolutionMultiplicity a v)) :
      (2 * Real.pi * I : ℂ)⁻¹ * (∮ z in C((0 : ℂ), R), φ v k z) =
        Complex.exp (-v * L) *
          (L ^ (k - 1) / ((k - 1).factorial : ℂ) *
            (iteratedDeriv (convolutionMultiplicity a v - k)
              (convolutionOutsideProduct a v) 0 /
                ((convolutionMultiplicity a v - k).factorial : ℂ))) := by
    have hfun : (fun z : ℂ => φ v k z) =
        (fun z => c v k * (Complex.exp (z * L) * ((z + v) ^ k)⁻¹)) := by
      funext z
      simp only [φ]
      ring
    rw [hfun, circleIntegral.integral_const_mul,
      circleIntegral_exp_mul_inv_pow L 0 v (ρ := R) k (Finset.mem_Icc.mp hk).1
        (by simpa using hValueRadius v hv),
      partialFraction_coeff_eq r a c hc v hv k hk]
    field_simp [Complex.two_pi_I_ne_zero, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
  have hsumEval (v : ℂ) (hv : v ∈ convolutionCostValues a) :
      ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
        (2 * Real.pi * I : ℂ)⁻¹ * (∮ z in C((0 : ℂ), R), φ v k z) =
          Complex.exp (-v * L) * convolutionResiduePolynomial a v L := by
    calc
      _ = ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
            Complex.exp (-v * L) *
              (L ^ (k - 1) / ((k - 1).factorial : ℂ) *
                (iteratedDeriv (convolutionMultiplicity a v - k)
                  (convolutionOutsideProduct a v) 0 /
                    ((convolutionMultiplicity a v - k).factorial : ℂ))) := by
        apply Finset.sum_congr rfl
        intro k hk
        exact hEval v hv k hk
      _ = Complex.exp (-v * L) * convolutionResiduePolynomial a v L := by
        rw [← Finset.mul_sum,
          sum_Icc_one_eq_range (convolutionMultiplicity a v)
            (fun k => L ^ (k - 1) / ((k - 1).factorial : ℂ) *
              (iteratedDeriv (convolutionMultiplicity a v - k)
                (convolutionOutsideProduct a v) 0 /
                  ((convolutionMultiplicity a v - k).factorial : ℂ)))]
        congr 1
        apply Finset.sum_congr rfl
        intro l hl
        have hsub : convolutionMultiplicity a v - (l + 1) =
            convolutionMultiplicity a v - 1 - l := by
          have := Finset.mem_range.mp hl
          omega
        simp [hsub]

  calc
    exponentialConvolution (List.ofFn a) L =
        normalizedCircleIntegral R (fun s => Complex.exp (s * L) * ∏ j, (s + a j)⁻¹) :=
      exponentialConvolution_eq_circleIntegral r a L R hRadius
    _ = (2 * Real.pi * I : ℂ)⁻¹ *
        (∮ z in C((0 : ℂ), R), Complex.exp (z * L) * ∏ j, (z + a j)⁻¹) :=
      normalizedCircleIntegral_eq R _
    _ = ∑ v ∈ convolutionCostValues a,
          Complex.exp (-v * L) * convolutionResiduePolynomial a v L := by
      rw [circleIntegral.integral_congr hRnonneg hdecomp, hsumIntegral]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      exact hsumEval v hv

end Hilbert16.MixedLayers
