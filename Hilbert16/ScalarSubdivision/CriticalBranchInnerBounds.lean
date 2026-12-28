import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchInnerData
import Hilbert16.ScalarSubdivision.CriticalBranchInnerField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.CriticalBranchRemainders
import Hilbert16.ScalarSubdivision.InnerPolynomialBounds
import Hilbert16.ScalarSubdivision.InnerPolynomialUpperBounds
import Hilbert16.ScalarSubdivision.NormalizedInnerCoefficients
import Hilbert16.ScalarSubdivision.ScaledTaylorRemainders
/-! # Uniform larger-disk bounds for the full inner field -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

namespace RegularCriticalBranch

def innerUpperConstant (C : RegularCriticalBranch P B n θ) (K H δ α : ℝ) : ℝ :=
  innerPolynomialUpperBound n (K ^ (n + 1)) (2 * H) +
    ((2 * H) ^ (n + 2) * C.remainderConstant) * δ + α * (2 * H)

theorem innerUpperConstant_positive (C : RegularCriticalBranch P B n θ)
    {K H δ α : ℝ} (hK : 0 ≤ K) (hH : 0 < H) (hδ : 0 ≤ δ) (hα : 0 ≤ α) :
    0 < C.innerUpperConstant K H δ α := by
  have hpoly := innerPolynomialUpperBound_positive n (pow_nonneg hK (n + 1))
    (show 0 < 2 * H by positivity)
  have hE : 0 ≤ ((2 * H) ^ (n + 2) * C.remainderConstant) * δ :=
    mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _) C.remainderConstant_positive.le) hδ
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hpoly hE)
    (mul_nonneg hα (by positivity))

/-- The full inner field is bounded by a fixed constant times its actual
leading scale on a specified larger disk. Source: 09-subdivision.tex:487–515. -/
theorem innerExtension_norm_le (C : RegularCriticalBranch P B n θ)
    {q : Space (a + 1)} (hq : q ∈ C.center.base) {K H δ α s h γ : ℝ}
    (hK : 1 ≤ K) (hH : 0 < H) (hα : 0 ≤ α) (hs : 0 < s) (hsδ : s ≤ δ)
    (hroom : s * (2 * H) ≤ B.radius / 2) (hscale : C.radius q ≤ K * s)
    (hh : h ≠ 0) (hslope : |γ / C.innerLeading q h s| ≤ α)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (2 * H)) :
    ‖C.innerExtension q h s γ z‖ ≤ |C.innerLeading q h s| * C.innerUpperConstant K H δ α := by
  obtain ⟨E, _, heq, hE, _⟩ := C.exists_inner_field_error hq hs hH hroom h γ
  have hz' : ‖z‖ ≤ 2 * H := by
    simpa only [dist_zero_right] using (Metric.mem_ball.mp hz).le
  have hcoeff (j : Fin (n + 1)) : |C.innerCoefficients s q j| ≤ K ^ (n + 1) :=
    normalizedLowerCoefficients_bound _ _ hs hK hscale j
  have hpoly := innerMonicPolynomial_norm_le (C.innerCoefficients s q)
    (pow_nonneg (show 0 ≤ K by linarith) _) hcoeff hz'
  have hEbound : ‖E z‖ ≤ ((2 * H) ^ (n + 2) * C.remainderConstant) * δ :=
    (hE z hz).trans (mul_le_mul_of_nonneg_left hsδ
      (mul_nonneg (pow_nonneg (by positivity) _) C.remainderConstant_positive.le))
  have hsum : ‖(innerMonicPolynomial (C.innerCoefficients s q)).eval z + E z‖ ≤
      innerPolynomialUpperBound n (K ^ (n + 1)) (2 * H) +
        ((2 * H) ^ (n + 2) * C.remainderConstant) * δ :=
    (norm_add_le _ _).trans (add_le_add hpoly hEbound)
  have hL := C.innerLeading_ne_zero hq hh (ne_of_gt hs)
  have hγ : |γ| ≤ α * |C.innerLeading q h s| := by
    rw [abs_div] at hslope
    exact (div_le_iff₀ (abs_pos.mpr hL)).mp hslope
  rw [heq z]
  apply (norm_sub_le _ _).trans
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ |C.innerLeading q h s| *
        (innerPolynomialUpperBound n (K ^ (n + 1)) (2 * H) +
          ((2 * H) ^ (n + 2) * C.remainderConstant) * δ) +
          (α * |C.innerLeading q h s|) * (2 * H) :=
      add_le_add (mul_le_mul_of_nonneg_left hsum (abs_nonneg _))
        (mul_le_mul hγ hz' (norm_nonneg z) (mul_nonneg hα (abs_nonneg _)))
    _ = _ := by unfold innerUpperConstant; ring

end RegularCriticalBranch

#print axioms RegularCriticalBranch.innerUpperConstant_positive
#print axioms RegularCriticalBranch.innerExtension_norm_le

end Hilbert16.ScalarSubdivision
