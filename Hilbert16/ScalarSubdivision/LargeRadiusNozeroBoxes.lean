import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientScaleRadius
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchConstantFields
import Hilbert16.ScalarSubdivision.CriticalBranchExtensions
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.MonomialFieldBounds
import Hilbert16.ScalarSubdivision.ScalarRestrictions
/-! # Actual order-zero boxes at large coefficient balance radius -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic)

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

namespace RegularCriticalBranch

def guardedTranslatedExtension (C : RegularCriticalBranch P B n θ)
    (p : Space a) (τ : ℝ) (z : ℂ) : ℂ := by
  classical
  exact if Fin.snoc p τ ∈ C.center.base then C.translatedExtension (Fin.snoc p τ) z else 0

theorem guardedTranslatedExtension_eq (C : RegularCriticalBranch P B n θ)
    {p : Space a} {τ : ℝ} (hq : Fin.snoc p τ ∈ C.center.base) :
    C.guardedTranslatedExtension p τ = C.translatedExtension (Fin.snoc p τ) := by
  funext z
  simp only [guardedTranslatedExtension, if_pos hq]

theorem guardedTranslatedExtension_analytic (C : RegularCriticalBranch P B n θ)
    {R : ℝ} (hroom : 2 * R ≤ B.radius) (p : Space a) (τ : ℝ) :
    AnalyticOnNhd ℂ (C.guardedTranslatedExtension p τ) (Metric.ball 0 (2 * R)) := by
  classical
  by_cases hq : Fin.snoc p τ ∈ C.center.base
  · rw [C.guardedTranslatedExtension_eq hq]
    exact (C.translatedExtension_analytic hq).mono (Metric.ball_subset_ball hroom)
  · have heq : C.guardedTranslatedExtension p τ = fun _ => 0 := by
      funext z
      simp only [guardedTranslatedExtension, if_neg hq]
    rw [heq]
    exact analyticOnNhd_const

/-- The large-radius alternative is an actual nozero box of order zero,
with scale half the full constant coefficient and a uniform larger disk.
Source: 09-subdivision.tex:454–465. -/
theorem exists_largeRadiusNozeroBox (C : RegularCriticalBranch P B n θ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ 2 * R < B.radius ∧
      ∀ (U : Set (Space (a + 2))) (hsub : U ⊆ C.positiveCenterPiece.region)
        (hopen : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U})
        (hdef : GloballySubanalytic U),
        (∀ x ∈ U, C.largeRadiusValid δ (clockBasePoint P x) ∧
          |(C.positiveCenterPiece.coordinate x).2| < R) →
        ∃ Q : UniformBoxForm (restrictScalarPiece C.positiveCenterPiece U hsub hopen hdef),
          Q.order = 0 ∧ Q.radius = R ∧ Q.constant = 3 ∧
            Q.extension = C.guardedTranslatedExtension := by
  obtain ⟨R, hR, hroom, hfields⟩ := C.exists_largeRadius_constant_field hδ (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨R, hR, hroom, fun U hsub hopen hdef hdata => ?_⟩
  let T := restrictScalarPiece C.positiveCenterPiece U hsub hopen hdef
  have hbase {x : Space (a + 2)} (hx : x ∈ U) : clockBasePoint P x ∈ C.center.base :=
    (hdata x hx).1.1
  have hclock (x : Space (a + 2)) :
      Fin.snoc (fun j => x (Fin.castAdd 2 j)) (T.coordinate x).1 = clockBasePoint P x := by
    rw [clockBasePoint_eq]
    rfl
  refine ⟨{
    order := 0
    radius := R
    constant := 3
    radius_positive := hR
    constant_positive := by norm_num
    scale := fun p τ => |C.coefficient 0 (Fin.snoc p τ)| / 2
    scale_positive := ?_
    extension := C.guardedTranslatedExtension
    analytic := C.guardedTranslatedExtension_analytic hroom.le
    actual := ?_
    estimates := ?_ }, rfl, rfl, rfl, rfl⟩
  · intro x hx
    rw [hclock x]
    exact half_pos (abs_pos.mpr (C.largeRadius_constant_ne_zero hδ (hdata x hx).1))
  · intro x hx
    change C.guardedTranslatedExtension (fun j => x (Fin.castAdd 2 j)) (T.coordinate x).1
      ((T.coordinate x).2 : ℂ) = (T.scalar (fun j => x (Fin.castAdd 2 j)) (T.coordinate x) : ℂ)
    rw [C.guardedTranslatedExtension_eq (by rw [hclock x]; exact hbase hx), hclock x]
    exact C.translatedExtension_actual (hsub hx).1
  · intro x hx
    obtain ⟨E, _, hfield, hE⟩ := hfields _ (hdata x hx).1
    have heq := C.guardedTranslatedExtension_eq (by rw [hclock x]; exact hbase hx)
    rw [hclock x] at heq
    have habs : 0 ≤ |C.coefficient 0 (clockBasePoint P x)| := abs_nonneg _
    refine ⟨(hdata x hx).2, ?_, ?_⟩
    · intro z hz
      rw [heq, hclock x, hfield z, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hnorm : ‖1 + E z‖ ≤ 1 + ‖E z‖ := by simpa only [norm_one] using norm_add_le (1 : ℂ) (E z)
      have hbound := mul_le_mul_of_nonneg_left hnorm habs
      have hsmall := hE z hz
      nlinarith
    · simp only [Nat.zero_add, Finset.sum_range_one, iteratedDeriv_zero]
      rw [heq, hclock x, hfield, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hz : ((T.coordinate x).2 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * R) := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
        have hstate := (hdata x hx).2
        change |(T.coordinate x).2| < R at hstate
        linarith
      have hlower := normalized_monomial_factor_lower_bound (hE _ hz).le
      have hmul := mul_le_mul_of_nonneg_left hlower habs
      nlinarith

end RegularCriticalBranch

#print axioms RegularCriticalBranch.guardedTranslatedExtension_analytic
#print axioms RegularCriticalBranch.exists_largeRadiusNozeroBox

end Hilbert16.ScalarSubdivision
