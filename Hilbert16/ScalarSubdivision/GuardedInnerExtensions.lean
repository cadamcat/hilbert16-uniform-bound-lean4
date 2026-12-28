import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchInnerField
/-! # Total inner extensions retaining valid physical clock fibers -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

namespace RegularCriticalBranch

def innerClockValid (C : RegularCriticalBranch P B n θ)
    (s : Space (a + 1) → ℝ) (H : ℝ) (q : Space (a + 1)) : Prop :=
  q ∈ C.center.base ∧ 0 < s q ∧ s q * (2 * H) ≤ B.radius / 2

/-- Invalid clock fibers are assigned the zero extension; on every valid
fiber the original full inner field is retained exactly.
Source: 09-subdivision.tex:487–510. -/
def guardedInnerExtension (C : RegularCriticalBranch P B n θ)
    (s h γ : Space (a + 1) → ℝ) (H : ℝ) (p : Space a) (τ : ℝ) (z : ℂ) : ℂ := by
  classical
  exact if C.innerClockValid s H (Fin.snoc p τ) then
    C.innerExtension (Fin.snoc p τ) (h (Fin.snoc p τ)) (s (Fin.snoc p τ)) (γ (Fin.snoc p τ)) z
  else 0

theorem guardedInnerExtension_eq (C : RegularCriticalBranch P B n θ)
    (s h γ : Space (a + 1) → ℝ) {H : ℝ} {p : Space a} {τ : ℝ}
    (hv : C.innerClockValid s H (Fin.snoc p τ)) :
    C.guardedInnerExtension s h γ H p τ =
      C.innerExtension (Fin.snoc p τ) (h (Fin.snoc p τ)) (s (Fin.snoc p τ)) (γ (Fin.snoc p τ)) := by
  classical
  funext z
  simp only [guardedInnerExtension, if_pos hv]

theorem guardedInnerExtension_eq_zero (C : RegularCriticalBranch P B n θ)
    (s h γ : Space (a + 1) → ℝ) {H : ℝ} {p : Space a} {τ : ℝ}
    (hv : ¬ C.innerClockValid s H (Fin.snoc p τ)) :
    C.guardedInnerExtension s h γ H p τ = fun _ => 0 := by
  classical
  funext z
  simp only [guardedInnerExtension, if_neg hv]

/-- Every parameter and clock has an analytic extension on the same
larger disk, including unused clock fibers.
Source: 09-subdivision.tex:487–510. -/
theorem guardedInnerExtension_analytic (C : RegularCriticalBranch P B n θ)
    (s h γ : Space (a + 1) → ℝ) {H : ℝ} (hH : 0 < H) (p : Space a) (τ : ℝ) :
    AnalyticOnNhd ℂ (C.guardedInnerExtension s h γ H p τ) (Metric.ball 0 (2 * H)) := by
  by_cases hv : C.innerClockValid s H (Fin.snoc p τ)
  · rw [C.guardedInnerExtension_eq s h γ hv]
    exact C.innerExtension_analytic hv.1 hv.2.1 hH hv.2.2 _ _
  · rw [C.guardedInnerExtension_eq_zero s h γ hv]
    exact fun _ _ => analyticAt_const

end RegularCriticalBranch

#print axioms RegularCriticalBranch.guardedInnerExtension_eq
#print axioms RegularCriticalBranch.guardedInnerExtension_eq_zero
#print axioms RegularCriticalBranch.guardedInnerExtension_analytic

end Hilbert16.ScalarSubdivision
