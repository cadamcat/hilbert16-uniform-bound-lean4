import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchExtensions
import Hilbert16.ScalarSubdivision.CriticalBranchOuterFields
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.CriticalNumeratorNonvanishing
import Hilbert16.ScalarSubdivision.CriticalRationalCircleIdentity
import Hilbert16.ScalarSubdivision.RationalAnalytic
import Hilbert16.ScalarSubdivision.RationalCoefficientNormalization
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalMonomialCircle
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.SignedNearCenterPieces
import Hilbert16.ScalarSubdivision.SignedNearRationalDisks
/-! # Actual signed numerator activity and outer coefficient ratios -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a M q n : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {R : RationalScalarData P M q} {ρ : ℝ} {B : UniformBoxForm P} {θ : ℝ}

/-- The full critical branch and uniform denominator bounds determine
outer coefficient margins before any displacement cutoff or state point.
Both signs use the original translated field, with its exact drift and
positive normalization scale. Source: 09-subdivision.tex:433–477. -/
theorem RegularCriticalBranch.exists_signed_outer_coefficient_ratios
    (C : RegularCriticalBranch P B n θ) (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (hroom : ∀ v ∈ C.center.base, |C.center.center v| < ρ)
    {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ α δ : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < δ ∧ δ < min ρ B.radius / 4 ∧ δ ≤ 1 ∧
      ∀ (ν : ℝ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (ρ' : ℝ)
        (D' : RationalDiskData (R.signedNear C.center ν hσ) ρ')
        (hN' : ∀ x ∈ (signedNearCenterPiece P C.center ν hσ).region,
          (R.signedNear C.center ν hσ).numerator (clockBasePoint (signedNearCenterPiece P C.center ν hσ) x) ≠ 0)
        (v : Space (a + 1)), v ∈ C.center.base → v ∈ D'.base →
        (∀ k ≤ q, |((D'.normalizedData hN').denominator v).coeff k| ≤ K) →
        ∀ r : ℝ, 0 < r → r < δ → r < 2 * ρ' → C.radius v ≤ α * r / 2 →
          let N := (D'.normalizedData hN').numerator v
          let Q := (D'.normalizedData hN').denominator v
          N.coeff (n + 1) ≠ 0 ∧
            (∀ k, k ≠ n + 1 → |N.coeff k / N.coeff (n + 1)| * r ^ k / r ^ (n + 1) < ε) ∧
            ∀ k, 0 < k → k ≤ q → |Q.coeff k| * r ^ k < ε := by
  let γ := min (1 / 16 : ℝ) (ε / 16)
  have hγ : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγsmall : γ ≤ 1 / 16 := min_le_left _ _
  have hγε : γ ≤ ε / 16 := min_le_right _ _
  obtain ⟨α, δ₀, hα, hαone, hδ₀, _, hfields⟩ := C.exists_outer_monomial_field hγ
  let K₀ := (q + 1 : ℝ) * K
  have hK₀ : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  have hKq : (q : ℝ) * K ≤ K₀ := by dsimp only [K₀]; nlinarith
  have hKK : K ≤ K₀ := by dsimp only [K₀]; nlinarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ (q : ℝ))]
  let δ := min δ₀ (min (min ρ B.radius / 8) (min 1 (γ / (K₀ + 1))))
  have hmin : 0 < min ρ B.radius := lt_min D.radius_positive B.radius_positive
  have hδ : 0 < δ := lt_min hδ₀ (lt_min (by positivity)
    (lt_min zero_lt_one (div_pos hγ (by linarith))))
  have hδ₀le : δ ≤ δ₀ := min_le_left _ _
  have hδroom : δ ≤ min ρ B.radius / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hδone : δ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδK : δ * (K₀ + 1) ≤ γ :=
    (le_div_iff₀ (show (0 : ℝ) < K₀ + 1 by linarith)).mp
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨α, δ, hα, hαone, hδ, by linarith, hδone,
    fun ν σ hσ ρ' D' hN' v hv hvD hcoeff r hr hrδ hrρ hscale => ?_⟩
  let N := (D'.normalizedData hN').numerator v
  let Q := (D'.normalizedData hN').denominator v
  let Nc := N.map Complex.ofRealHom
  let Qc := Q.map Complex.ofRealHom
  have hrδ₀ : r < δ₀ := hrδ.trans_le hδ₀le
  have hrone : r ≤ 1 := hrδ.le.trans hδone
  have hKr : K₀ * r < γ := by
    have h := mul_lt_mul_of_pos_right hrδ (show (0 : ℝ) < K₀ + 1 by linarith)
    nlinarith
  have hrroom : r < min ρ B.radius := by linarith
  have hQdegree : Qc.natDegree ≤ q := Polynomial.natDegree_map_le.trans
    ((D'.normalizedData hN').denominator_degree v)
  have hQzero : Qc.coeff 0 = 1 := by
    rw [Polynomial.coeff_map]
    change Complex.ofRealHom ((normalizedRationalDenominator
      ((R.signedNear C.center ν hσ).denominator v)).coeff 0) = 1
    rw [Polynomial.coeff_zero_eq_eval_zero, normalizedRationalDenominator_center _ (D'.denominator_center_ne hvD)]
    rfl
  have hQcoeff (k : ℕ) (hk : k ≤ q) : ‖Qc.coeff k‖ ≤ K := by
    simpa only [Nc, Qc, Polynomial.coeff_map, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs] using hcoeff k hk
  obtain ⟨E, _, hfield, hsmall⟩ := hfields v hv
  have hσnorm (z : ℂ) : ‖(σ : ℂ) * z‖ = ‖z‖ := by
    rcases hσ with rfl | rfl <;> simp
  have hσne : (σ : ℂ) ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  let leading : ℂ := (σ : ℂ) * (σ : ℂ) ^ (n + 1) * (C.coefficient (n + 1) v : ℂ)
  have hleading : leading ≠ 0 := mul_ne_zero (mul_ne_zero hσne (pow_ne_zero _ hσne))
    (by exact_mod_cast C.coefficient_leading_ne_zero hv)
  have hE : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖E ((σ : ℂ) * z)‖ ≤ γ := by
    intro z hz
    have hnorm : ‖(σ : ℂ) * z‖ = r := hσnorm z |>.trans
      (by simpa only [Metric.mem_sphere, dist_zero_right] using hz)
    have hwne : (σ : ℂ) * z ≠ 0 := norm_pos_iff.mp (by rwa [hnorm])
    have hs := hsmall _ hwne (by rwa [hnorm]) (by rwa [hnorm])
    linarith [norm_nonneg (((σ : ℂ) * z) * deriv E ((σ : ℂ) * z))]
  have hD : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖Qc.eval z - 1‖ ≤ γ := by
    intro z hz
    have hnorm : ‖z‖ = r := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
    exact (polynomial_denominator_circle_bound Qc hQdegree hQzero hK hr.le hrone hQcoeff hnorm).trans
      ((mul_le_mul_of_nonneg_right hKq hr.le).trans hKr.le)
  have hidentity : ∀ z ∈ Metric.sphere (0 : ℂ) r,
      ((D'.normalizedData hN').scale v : ℂ) * Nc.eval z =
        leading * z ^ (n + 1) * (1 + E ((σ : ℂ) * z)) * Qc.eval z := by
    intro z hz
    have hnorm : ‖z‖ = r := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
    have hreg : Qc.eval z ≠ 0 := by
      dsimp only [Qc]
      rw [Polynomial.eval_map]
      change (Polynomial.C (((R.signedNear C.center ν hσ).denominator v).eval 0)⁻¹ *
        (R.signedNear C.center ν hσ).denominator v).eval₂ Complex.ofRealHom z ≠ 0
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
      exact mul_ne_zero (by
        simpa only [map_inv₀, Complex.ofRealHom_eq_coe, ne_eq, inv_eq_zero, Complex.ofReal_eq_zero]
          using D'.denominator_center_ne hvD)
        (D'.denominator_regular v hvD z (by simpa only [Metric.mem_ball, dist_zero_right, hnorm] using hrρ))
    have hNv := C.signedNear_numerator_ne D hN hroom ν hσ hv
    have heq := C.normalized_signed_extension_identity D hN ν hσ D' hN' hv hvD hNv
      (hroom v hv) (by rwa [hnorm])
    change ((D'.normalizedData hN').scale v : ℂ) *
      (N.eval₂ Complex.ofRealHom z / Q.eval₂ Complex.ofRealHom z) = _ at heq
    simp only [← Polynomial.eval_map] at heq
    rw [← mul_div_assoc] at heq
    have hcross := (div_eq_iff hreg).mp heq
    have hwne : (σ : ℂ) * z ≠ 0 := norm_pos_iff.mp (by rw [hσnorm, hnorm]; exact hr)
    rw [hfield _ hwne, mul_pow] at hcross
    exact hcross.trans (by dsimp only [leading]; ring)
  have hsmallhalf : γ * (1 + γ) + γ ≤ 1 / 2 := by nlinarith
  have hsmallε : 2 * (γ * (1 + γ) + γ) < ε := by nlinarith
  obtain ⟨hactive, _, hratios⟩ := rational_coefficient_ratios_of_circle Nc Qc hleading (n + 1)
    (fun z => E ((σ : ℂ) * z)) hr hγ.le hγ.le hsmallhalf hidentity hE hD
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    apply hactive
    simpa only [Nc, N, Polynomial.coeff_map, hz, map_zero]
  · intro k hk
    have h := (hratios k hk).trans_lt hsmallε
    simpa only [Nc, Polynomial.coeff_map, Complex.ofRealHom_eq_coe, ← Complex.ofReal_div,
      Complex.norm_real, Real.norm_eq_abs] using h
  · intro k hk hkq
    have hpow : r ^ k ≤ r := by
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      rw [pow_succ]
      exact mul_le_of_le_one_left hr.le (pow_le_one₀ hr.le hrone)
    have hb : |Q.coeff k| * r ^ k ≤ K₀ * r :=
      mul_le_mul ((hcoeff k hkq).trans hKK) hpow (pow_nonneg hr.le _) hK₀
    exact hb.trans_lt (hKr.trans_le (by linarith))

#print axioms RegularCriticalBranch.exists_signed_outer_coefficient_ratios

end Hilbert16.ScalarSubdivision
