import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientScaleRadius
import Hilbert16.ScalarSubdivision.ConstantScaleDominance
import Hilbert16.ScalarSubdivision.ConstantTaylorBounds
import Hilbert16.ScalarSubdivision.ConstantTaylorFields
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchExtensions
import Hilbert16.ScalarSubdivision.CriticalBranchOuterFields
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.CriticalBranchRemainders
import Hilbert16.ScalarSubdivision.OuterMonomialMargins
/-! # Uniform constant-dominated fields on full critical branches -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

namespace RegularCriticalBranch

def largeRadiusValid (C : RegularCriticalBranch P B n θ) (δ : ℝ)
    (q : Space (a + 1)) : Prop :=
  q ∈ C.center.base ∧ δ ≤ C.radius q ∧ ∀ j : Fin (n + 1), j ≠ 0 →
    coefficientBalanceRadius (C.coefficient (n + 1) q)
      (fun j : Fin (n + 1) => C.coefficient j.val q) j < δ

theorem largeRadius_constant_attained (C : RegularCriticalBranch P B n θ)
    {δ : ℝ} (hδ : 0 < δ) {q : Space (a + 1)} (hq : C.largeRadiusValid δ q) :
    coefficientBalanceRadius (C.coefficient (n + 1) q)
      (fun j : Fin (n + 1) => C.coefficient j.val q) 0 = C.radius q :=
  coefficientScaleRadius_constant_attained _ _ hδ hq.2.1 hq.2.2

theorem largeRadius_constant_ne_zero (C : RegularCriticalBranch P B n θ)
    {δ : ℝ} (hδ : 0 < δ) {q : Space (a + 1)} (hq : C.largeRadiusValid δ q) :
    C.coefficient 0 q ≠ 0 :=
  coefficientScaleRadius_constant_ne_zero _ _ (hδ.trans_le hq.2.1)
    (C.largeRadius_constant_attained hδ hq)

theorem largeRadius_coefficient_weight (C : RegularCriticalBranch P B n θ)
    {δ : ℝ} (hδ : 0 < δ) {q : Space (a + 1)} (hq : C.largeRadiusValid δ q)
    {k : ℕ} (hk : k ≤ n + 1) :
    |C.coefficient k q / C.coefficient 0 q| * C.radius q ^ k ≤ 1 := by
  have hconstant := C.largeRadius_constant_attained hδ hq
  have hS := hδ.trans_le hq.2.1
  by_cases heq : k = n + 1
  · subst k
    exact (coefficientScaleRadius_leading_constant_weight (C.coefficient_leading_ne_zero hq.1)
      (fun j : Fin (n + 1) => C.coefficient j.val q) hS hconstant).le
  · exact coefficientScaleRadius_constant_weights (C.coefficient_leading_ne_zero hq.1)
      (fun j : Fin (n + 1) => C.coefficient j.val q) hS hconstant ⟨k, by omega⟩

/-- A large balance radius with small positive lower radii gives a
uniform complex disk on which the full field is arbitrarily close to
its actual constant coefficient. No center-derivative bound is needed.
Source: 09-subdivision.tex:454–465. -/
theorem exists_largeRadius_constant_field (C : RegularCriticalBranch P B n θ)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ 2 * R < B.radius ∧
      ∀ q, C.largeRadiusValid δ q → ∃ E : ℂ → ℂ,
        AnalyticOnNhd ℂ E (Metric.ball 0 B.radius) ∧
        (∀ z, C.translatedExtension q z = (C.coefficient 0 q : ℂ) * (1 + E z)) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) (2 * R), ‖E z‖ < ε := by
  obtain ⟨η, σ, hη, hηone, hσ, hσroom, hsmall⟩ :=
    exists_outer_monomial_margins (n + 1) B.radius_positive
      C.remainderConstant_positive.le hε
  let R := min (σ / 4) (η * δ / 4)
  have hR : 0 < R := lt_min (by positivity) (by positivity)
  have hRσ : R ≤ σ / 4 := min_le_left _ _
  have hRδ : R ≤ η * δ / 4 := min_le_right _ _
  refine ⟨R, hR, by linarith, fun q hq => ?_⟩
  obtain ⟨H, hH, hfield, hbound⟩ := C.exists_bounded_remainder hq.1
  let E := constantTaylorCorrection (C.coefficient · q) (n + 1) H
  refine ⟨E, fun z hz => constantTaylorCorrection_analyticAt _ _ (hH z hz),
    constant_taylor_field_identity _ _ _ _ (C.largeRadius_constant_ne_zero hδ hq) hfield, ?_⟩
  intro z hz
  have hnz : ‖z‖ < 2 * R := by simpa only [dist_zero_right] using Metric.mem_ball.mp hz
  have hzS : ‖z‖ ≤ η * C.radius q := by
    have h := mul_le_mul_of_nonneg_left hq.2.1 hη.le
    nlinarith
  have hHz := hbound z (Metric.mem_closedBall.mpr (by
    simpa only [dist_zero_right] using (show ‖z‖ ≤ B.radius / 2 by linarith)))
  have hb := constantTaylorCorrection_bound (C.coefficient · q) (n + 1) H
    (C.radius_nonneg q) hη.le hηone
    (fun k hk => C.largeRadius_coefficient_weight hδ hq (by
      have := Finset.mem_range.mp hk
      omega))
    (C.largeRadius_coefficient_weight hδ hq (le_refl _)) hzS hHz
  change ‖E z‖ ≤ _ at hb
  have hM := C.remainderConstant_positive
  have hm : 0 ≤ (n + 1 : ℝ) * η := mul_nonneg (by positivity) hη.le
  exact hb.trans_lt (by push_cast at hsmall ⊢; nlinarith)

theorem constant_field_actual (C : RegularCriticalBranch P B n θ)
    {q : Space (a + 1)} {E : ℂ → ℂ}
    (hfield : ∀ z, C.translatedExtension q z = (C.coefficient 0 q : ℂ) * (1 + E z))
    {x : Space (a + 2)} (hx : x ∈ P.region) (hqx : clockBasePoint P x = q) :
    C.positiveCenterPiece.scalar (fun j => x (Fin.castAdd 2 j))
        (C.positiveCenterPiece.coordinate x) =
      C.coefficient 0 q * (1 + (E (C.positiveCenterPiece.coordinate x).2).re) := by
  have hactual := C.translatedExtension_actual hx
  rw [hqx, hfield] at hactual
  have hre := congrArg Complex.re hactual
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.add_re, Complex.one_re] using hre.symm

end RegularCriticalBranch

#print axioms RegularCriticalBranch.largeRadius_constant_attained
#print axioms RegularCriticalBranch.largeRadius_constant_ne_zero
#print axioms RegularCriticalBranch.largeRadius_coefficient_weight
#print axioms RegularCriticalBranch.exists_largeRadius_constant_field
#print axioms RegularCriticalBranch.constant_field_actual

end Hilbert16.ScalarSubdivision
