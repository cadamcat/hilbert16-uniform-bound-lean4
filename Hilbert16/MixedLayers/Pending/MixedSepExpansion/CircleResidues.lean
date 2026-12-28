import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionCostValues
import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionMultiplicity
import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionOutsideProduct
import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionResiduePolynomial
import Hilbert16.MixedLayers.Pending.CircleExpInvPow
import Hilbert16.MixedLayers.Pending.CircleExpInvPowOut
import Hilbert16.MixedLayers.Pending.ConvolutionSeparated
import Hilbert16.MixedLayers.Pending.HighEstimatePieces
import Hilbert16.MixedLayers.Pending.PartialFractionCoeff
import Hilbert16.MixedLayers.Pending.PartialFractions
/-! # A localized residue formula for an exact convolution -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Complex Set Hilbert16.Blueprint.Elimination
open scoped BigOperators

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

private theorem partialFractionCircleSum (r : ℕ) (a : Fin (r + 1) → ℂ)
    (L : ℂ) (c : ℂ → ℕ → ℂ)
    (hc : ∀ s : ℂ, (∀ j, s + a j ≠ 0) →
      ∏ j, (s + a j)⁻¹ = ∑ v ∈ convolutionCostValues a,
        ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v), c v k * ((s + v) ^ k)⁻¹)
    (center : ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hNozero : ∀ s ∈ Metric.sphere center R, ∀ j, s + a j ≠ 0)
    (hClass : ∀ v ∈ convolutionCostValues a,
      ‖center + v‖ < R ∨ R < ‖center + v‖) :
    (2 * Real.pi * I)⁻¹ *
        (∮ s in C(center, R), Complex.exp (s * L) * ∏ j, (s + a j)⁻¹) =
      ∑ v ∈ convolutionCostValues a,
        if ‖center + v‖ < R then
          ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
            c v k * (L ^ (k - 1) * Complex.exp (-v * L) / ((k - 1).factorial : ℂ))
        else 0 := by
  classical
  have hvNozero (v : ℂ) (hv : v ∈ convolutionCostValues a)
      (s : ℂ) (hs : s ∈ Metric.sphere center R) : s + v ≠ 0 := by
    have hv' : v ∈ Finset.univ.image a := by simpa [convolutionCostValues] using hv
    rcases Finset.mem_image.mp hv' with ⟨j, -, hj⟩
    rw [← hj]
    exact hNozero s hs j
  have htermCont (v : ℂ) (hv : v ∈ convolutionCostValues a) (k : ℕ) :
      ContinuousOn (fun s : ℂ => c v k *
        (Complex.exp (s * L) * ((s + v) ^ k)⁻¹)) (Metric.sphere center R) := by
    have he : Continuous (fun s : ℂ => Complex.exp (s * L)) := by fun_prop
    have hp : Continuous (fun s : ℂ => (s + v) ^ k) := by fun_prop
    have hi : ContinuousOn (fun s : ℂ => ((s + v) ^ k)⁻¹) (Metric.sphere center R) :=
      hp.continuousOn.inv₀ fun s hs => pow_ne_zero _ (hvNozero v hv s hs)
    exact continuousOn_const.mul (he.continuousOn.mul hi)
  have hinnerCont (v : ℂ) (hv : v ∈ convolutionCostValues a) :
      ContinuousOn
        (fun s : ℂ => ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
          c v k * (Complex.exp (s * L) * ((s + v) ^ k)⁻¹)) (Metric.sphere center R) :=
    continuousOn_finsetSum _ (fun k hk => htermCont v hv k)
  have houterCont : ContinuousOn
      (fun s : ℂ => ∑ v ∈ convolutionCostValues a,
        ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
          c v k * (Complex.exp (s * L) * ((s + v) ^ k)⁻¹)) (Metric.sphere center R) :=
    continuousOn_finsetSum _ (fun v hv => hinnerCont v hv)
  have hPFsum :
      (∮ s in C(center, R), Complex.exp (s * L) *
        (∑ v ∈ convolutionCostValues a,
          ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
            c v k * ((s + v) ^ k)⁻¹)) =
        ∑ v ∈ convolutionCostValues a,
          ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
            c v k * (∮ s in C(center, R), Complex.exp (s * L) * ((s + v) ^ k)⁻¹) := by
    calc
      _ = ∮ s in C(center, R),
          (∑ v ∈ convolutionCostValues a,
            ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
              c v k * (Complex.exp (s * L) * ((s + v) ^ k)⁻¹)) := by
        apply circleIntegral.integral_congr hR
        intro s hs
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v hv
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ = _ := by
        rw [circleIntegral.integral_fun_sum (fun v hv =>
          (hinnerCont v hv).circleIntegrable hR)]
        apply Finset.sum_congr rfl
        intro v hv
        rw [circleIntegral.integral_fun_sum (fun k hk =>
          (htermCont v hv k).circleIntegrable hR)]
        apply Finset.sum_congr rfl
        intro k hk
        rw [circleIntegral.integral_const_mul]
  have hInt (v : ℂ) (hv : v ∈ convolutionCostValues a) (k : ℕ)
      (hk : k ∈ Finset.Icc 1 (convolutionMultiplicity a v)) :
      (∮ s in C(center, R), Complex.exp (s * L) * ((s + v) ^ k)⁻¹) =
        if ‖center + v‖ < R then
          2 * Real.pi * I *
            (L ^ (k - 1) * Complex.exp (-v * L) / ((k - 1).factorial : ℂ))
        else 0 := by
    rcases hClass v hv with hin | hout
    · simp [hin, circleIntegral_exp_mul_inv_pow L center v k
        (Finset.mem_Icc.mp hk).1 hin]
    · simp [not_lt_of_gt hout,
        circleIntegral_exp_mul_inv_pow_outside L center v hR k hout]
  have hPFEval :
      (∮ s in C(center, R), Complex.exp (s * L) *
        (∑ v ∈ convolutionCostValues a,
          ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
            c v k * ((s + v) ^ k)⁻¹)) =
        ∑ v ∈ convolutionCostValues a,
          if ‖center + v‖ < R then
            ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
              c v k * (2 * Real.pi * I) *
                (L ^ (k - 1) * Complex.exp (-v * L) / ((k - 1).factorial : ℂ))
          else 0 := by
    rw [hPFsum]
    apply Finset.sum_congr rfl
    intro v hv
    by_cases hin : ‖center + v‖ < R
    · simp only [if_pos hin]
      apply Finset.sum_congr rfl
      intro k hk
      rw [hInt v hv k hk]
      simp [hin] <;> ring
    · simp only [if_neg hin]
      apply Finset.sum_eq_zero
      intro k hk
      rw [hInt v hv k hk]
      simp [hin]
  have hP : (2 * Real.pi * I : ℂ) ≠ 0 := by simp
  have hProduct :
      (∮ s in C(center, R), Complex.exp (s * L) * ∏ j, (s + a j)⁻¹) =
        ∮ s in C(center, R), Complex.exp (s * L) *
          (∑ v ∈ convolutionCostValues a,
            ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
              c v k * ((s + v) ^ k)⁻¹) := by
    apply circleIntegral.integral_congr hR
    intro s hs
    change Complex.exp (s * L) * ∏ j, (s + a j)⁻¹ =
      Complex.exp (s * L) *
        (∑ v ∈ convolutionCostValues a,
          ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v), c v k * ((s + v) ^ k)⁻¹)
    rw [hc s (hNozero s hs)]
  calc
    _ = (2 * Real.pi * I)⁻¹ *
        (∮ s in C(center, R), Complex.exp (s * L) *
          (∑ v ∈ convolutionCostValues a,
            ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
              c v k * ((s + v) ^ k)⁻¹)) := by rw [hProduct]
    _ = ∑ v ∈ convolutionCostValues a,
          if ‖center + v‖ < R then
            ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
              c v k * (L ^ (k - 1) * Complex.exp (-v * L) /
                ((k - 1).factorial : ℂ))
          else 0 := by
      rw [hPFEval]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      by_cases hin : ‖center + v‖ < R
      · simp only [if_pos hin]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        field_simp [hP]
        <;> ring
      · simp [hin]

/-- A circle enclosing a selection of exact cost values gives exactly their residues. -/
theorem circleAt_eq_filtered_residues {r : ℕ} (a : Fin (r + 1) → ℂ) (L center : ℂ)
    (R : ℝ) (hR : 0 ≤ R)
    (hclass : ∀ v ∈ convolutionCostValues a, ‖center + v‖ < R ∨ R < ‖center + v‖) :
    convolutionCircleAt a L center R =
      ∑ v ∈ convolutionCostValues a, if ‖center + v‖ < R then
        Complex.exp (-v * L) * convolutionResiduePolynomial a v L else 0 := by
  classical
  obtain ⟨c, hc⟩ := exists_partialFractions r a
  have hnozero : ∀ s ∈ Metric.sphere center R, ∀ j, s + a j ≠ 0 := by
    intro s hs j hzero
    have hn : ‖center + a j‖ = R := by
      have heq : center + a j = -(s - center) := by linear_combination hzero
      rw [heq, norm_neg]
      simpa [Metric.mem_sphere, dist_eq_norm] using hs
    rcases hclass (a j) (Finset.mem_image_of_mem a (Finset.mem_univ j)) with h | h
    · linarith
    · linarith
  have hcircle := partialFractionCircleSum r a L c hc center R hR hnozero hclass
  unfold convolutionCircleAt
  rw [hcircle]
  apply Finset.sum_congr rfl
  intro v hv
  by_cases hin : ‖center + v‖ < R
  · simp only [if_pos hin]
    calc
      _ = ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
          Complex.exp (-v * L) * (L ^ (k - 1) / ((k - 1).factorial : ℂ) *
            (iteratedDeriv (convolutionMultiplicity a v - k) (convolutionOutsideProduct a v) 0 /
              ((convolutionMultiplicity a v - k).factorial : ℂ))) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [partialFraction_coeff_eq r a c hc v hv k hk]
        ring
      _ = Complex.exp (-v * L) * convolutionResiduePolynomial a v L := by
        rw [← Finset.mul_sum,
          sum_Icc_one_eq_range (convolutionMultiplicity a v)
            (fun k => L ^ (k - 1) / ((k - 1).factorial : ℂ) *
              (iteratedDeriv (convolutionMultiplicity a v - k) (convolutionOutsideProduct a v) 0 /
                ((convolutionMultiplicity a v - k).factorial : ℂ)))]
        congr 1
        apply Finset.sum_congr rfl
        intro l hl
        have hsub : convolutionMultiplicity a v - (l + 1) = convolutionMultiplicity a v - 1 - l := by omega
        simp [hsub]
  · simp [hin]

end Hilbert16.MixedLayers.MixedSepExpansion
