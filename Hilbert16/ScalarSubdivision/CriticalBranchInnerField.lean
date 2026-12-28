import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchExtensions
import Hilbert16.ScalarSubdivision.CriticalBranchInnerData
import Hilbert16.ScalarSubdivision.CriticalBranchRemainders
import Hilbert16.ScalarSubdivision.InnerPolynomialBounds
import Hilbert16.ScalarSubdivision.InnerTaylorIdentity
import Hilbert16.ScalarSubdivision.ScaledTaylorRemainders
/-! # The full inner field of an actual regular critical branch -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

namespace RegularCriticalBranch

def innerExtension (C : RegularCriticalBranch P B n θ) (q : Space (a + 1))
    (h s γ : ℝ) (z : ℂ) : ℂ :=
  (h : ℂ) * C.translatedExtension q ((s : ℂ) * z) / (s : ℂ) - (γ : ℂ) * z

def innerLeading (C : RegularCriticalBranch P B n θ) (q : Space (a + 1))
    (h s : ℝ) : ℝ := h * C.coefficient (n + 1) q * s ^ n

/-- The exact inner field has its actual normalized lower coefficients,
the full logarithmic drift, and an analytic error with uniform finite
jet bounds. Source: 09-subdivision.tex:479–510. -/
theorem exists_inner_field_error (C : RegularCriticalBranch P B n θ)
    {q : Space (a + 1)} (hq : q ∈ C.center.base) {s T : ℝ}
    (hs : 0 < s) (hT : 0 < T) (hroom : s * (2 * T) ≤ B.radius / 2) (h γ : ℝ) :
    ∃ E : ℂ → ℂ, AnalyticOnNhd ℂ E (Metric.ball 0 (2 * T)) ∧
      (∀ z, C.innerExtension q h s γ z = (C.innerLeading q h s : ℂ) *
        ((innerMonicPolynomial (C.innerCoefficients s q)).eval z + E z) - (γ : ℂ) * z) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) (2 * T),
        ‖E z‖ ≤ ((2 * T) ^ (n + 2) * C.remainderConstant) * s) ∧
      ∀ N : ℕ, ∀ z : ℂ, ‖z‖ ≤ 3 * T / 2 →
        (∑ j ∈ Finset.range (N + 1), ‖iteratedDeriv j E z‖) ≤
          scaledRemainderJetConstant (n + 2) N T C.remainderConstant * s := by
  obtain ⟨H, hH, hfield, hbound⟩ := C.exists_bounded_remainder hq
  refine ⟨scaledTaylorRemainder H (n + 2) s,
    scaledTaylorRemainder_analytic _ B.radius_positive hs.le hroom hH, ?_, ?_, ?_⟩
  · exact inner_taylor_field_identity (C.coefficient · q) H (C.translatedExtension q)
      (ne_of_gt hs) (C.coefficient_leading_ne_zero hq) h γ hfield
  · intro z hz
    exact scaledTaylorRemainder_bound _ hs.le C.remainderConstant_positive.le hroom hbound hz
  · intro N z hz
    exact scaledTaylorRemainder_jet_sum_bound _ N B.radius_positive hT hs.le
      C.remainderConstant_positive.le hroom hH hbound hz

theorem innerExtension_analytic (C : RegularCriticalBranch P B n θ)
    {q : Space (a + 1)} (hq : q ∈ C.center.base) {s T : ℝ}
    (hs : 0 < s) (hT : 0 < T) (hroom : s * (2 * T) ≤ B.radius / 2) (h γ : ℝ) :
    AnalyticOnNhd ℂ (C.innerExtension q h s γ) (Metric.ball 0 (2 * T)) := by
  obtain ⟨E, hE, heq, _, _⟩ := C.exists_inner_field_error hq hs hT hroom h γ
  have heqfun := funext heq
  rw [heqfun]
  intro z hz
  have hpoly : AnalyticAt ℂ
      (fun w => (innerMonicPolynomial (C.innerCoefficients s q)).eval w) z := by
    simp_rw [innerMonicPolynomial_eval]
    exact (analyticAt_id.pow _).add (Finset.analyticAt_fun_sum _ (fun j _ => by fun_prop))
  exact (analyticAt_const.mul (hpoly.add (hE z hz))).sub
    (analyticAt_const.mul analyticAt_id)

theorem innerLeading_ne_zero (C : RegularCriticalBranch P B n θ)
    {q : Space (a + 1)} (hq : q ∈ C.center.base) {h s : ℝ} (hh : h ≠ 0) (hs : s ≠ 0) :
    C.innerLeading q h s ≠ 0 :=
  mul_ne_zero (mul_ne_zero hh (C.coefficient_leading_ne_zero hq)) (pow_ne_zero _ hs)

end RegularCriticalBranch

#print axioms RegularCriticalBranch.exists_inner_field_error
#print axioms RegularCriticalBranch.innerExtension_analytic
#print axioms RegularCriticalBranch.innerLeading_ne_zero

end Hilbert16.ScalarSubdivision
