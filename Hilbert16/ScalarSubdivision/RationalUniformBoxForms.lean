import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.NormalizedRationalBoundsGoal
import Hilbert16.ScalarSubdivision.NormalizedRationalJets
import Hilbert16.ScalarSubdivision.PolynomialCoefficientScale
import Hilbert16.ScalarSubdivision.RationalJetFormulaGoal
/-! # Uniform scalar boxes from normalized rational families -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

/-- Exact positive coefficient scaling transfers the compact normalized
jet bounds to the actual physical scalar field, with a common box radius.
Source: 09-subdivision.tex:313–340. -/
theorem uniformBoxForm_of_normalized_rational
    (hformula : RationalJetFormulaStatement) (hupper : NormalizedRationalUpperBoundStatement)
    {d a : ℕ} {A : PolynomialFieldFamily d a} (P : ScalarIdentityPiece A)
    (M q : ℕ) {B R : ℝ} (hB : 0 ≤ B) (hR : 0 < R) (hroom : 2 * R * B ≤ 1 / 2)
    (L : Space a → ℝ → ℝ) (N : Space a → ℝ → Polynomial ℝ)
    (u : Space a → ℝ → Fin q → ℂ) (F : Space a → ℝ → ℂ → ℂ)
    (hanalytic : ∀ p τ, AnalyticOnNhd ℂ (F p τ) (Metric.ball 0 (2 * R)))
    (hactual : ∀ x ∈ P.region, F (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1
      (P.coordinate x).2 = (P.scalar (fun j => x (Fin.castAdd 2 j)) (P.coordinate x) : ℂ))
    (hdata : ∀ x ∈ P.region,
      let p := fun j : Fin a => x (Fin.castAdd 2 j)
      let τ := (P.coordinate x).1
      0 < L p τ ∧ (N p τ).natDegree ≤ M ∧ polynomialCoefficientScale M (N p τ) = 1 ∧
      (∀ k, ‖u p τ k‖ ≤ B) ∧ |(P.coordinate x).2| < R ∧
      ∀ z : ℂ, F p τ z = (L p τ : ℂ) *
        ((N p τ).eval₂ Complex.ofRealHom z / (inversePolePolynomial (u p τ)).eval z)) :
    ∃ box : UniformBoxForm P, box.order = M ∧ box.radius = R := by
  obtain ⟨c, hc, hlow⟩ := normalized_real_rational_jet_lower_bound hformula M q hB hR.le hroom
  let K : ℝ := max 1 (2 * R) ^ M * 2 ^ q
  have hK : 0 < K := mul_pos (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _)
    (pow_pos (by norm_num) _)
  refine ⟨{
    order := M
    radius := R
    constant := K / c
    radius_positive := hR
    constant_positive := div_pos hK hc
    scale := fun p τ => c * L p τ
    scale_positive := ?_
    extension := F
    analytic := hanalytic
    actual := hactual
    estimates := ?_ }, rfl, rfl⟩
  · intro x hx
    exact mul_pos hc (hdata x hx).1
  · intro x hx
    let p : Space a := fun j => x (Fin.castAdd 2 j)
    let τ := (P.coordinate x).1
    obtain ⟨hL, hdeg, hscale, hu, hz, heq⟩ := hdata x hx
    refine ⟨hz, ?_, ?_⟩
    · intro z hz
      have hznorm : ‖z‖ < 2 * R := by
        simpa only [Metric.mem_ball, dist_zero_right] using hz
      have hb := (hupper M q (N p τ) (u p τ) R B hR.le hB hroom hdeg hscale hu z
        hznorm.le).2
      rw [heq z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
      calc
        L p τ * ‖(N p τ).eval₂ Complex.ofRealHom z / (inversePolePolynomial (u p τ)).eval z‖
            ≤ L p τ * K := mul_le_mul_of_nonneg_left hb hL.le
        _ = K / c * (c * L p τ) := by field_simp [ne_of_gt hc]
    · have hb := hlow (N p τ) (u p τ) (P.coordinate x).2 hdeg hscale hu hz.le
      have hjet (k : ℕ) : iteratedDeriv k (F p τ) ((P.coordinate x).2 : ℂ) =
          (L p τ : ℂ) * iteratedDeriv k (fun w => (N p τ).eval₂ Complex.ofRealHom w /
            (inversePolePolynomial (u p τ)).eval w) ((P.coordinate x).2 : ℂ) := by
        rw [show F p τ = (fun w => (L p τ : ℂ) * ((N p τ).eval₂ Complex.ofRealHom w /
          (inversePolePolynomial (u p τ)).eval w)) from funext heq]
        exact iteratedDeriv_const_mul_field _ _
      change c * L p τ ≤ ∑ k ∈ Finset.range (M + 1),
        ‖iteratedDeriv k (F p τ) ((P.coordinate x).2 : ℂ)‖
      simp only [hjet, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [← Finset.mul_sum, abs_of_pos (show 0 < L p τ from hL)]
      calc
        c * L p τ = L p τ * c := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hb hL.le

#print axioms uniformBoxForm_of_normalized_rational

end Hilbert16.ScalarSubdivision
