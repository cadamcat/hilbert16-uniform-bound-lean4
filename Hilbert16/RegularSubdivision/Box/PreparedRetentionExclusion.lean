import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.PreparedCriticalIdentities
import Hilbert16.RegularSubdivision.Box.PreparedSmallSlopeBoxes
import Hilbert16.RegularSubdivision.Box.RetentionCutoffs
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.InheritedCoefficientBounds
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PreparedCriticalRadius
import Hilbert16.ScalarSubdivision.PreparedSlopeData
import Hilbert16.ScalarSubdivision.PreparedSlopeSubdivision
/-! # Exclusion of a second retention from the inherited absolute disk bound -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic PreparedFamily parameterBase)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ M : ℝ}

namespace RegularCriticalBranch

/-- After the finite exponent list is fixed, an inherited absolute bound
forces every sufficiently small actual inner scale into the zero-slope
or large-slope alternative. Source: 09-subdivision.tex:527–550. -/
theorem exists_prepared_retention_exclusion_reg (C : RegularCriticalBranch P B n θ) (hn : 0 < n)
    (hM : 0 ≤ M)
    (hbound : ∀ x ∈ P.region, ∀ z ∈ Metric.ball (0 : ℂ) (2 * B.radius),
      ‖B.extension (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 z‖ ≤ M)
    {I : Type*} [Fintype I] (γ : I → ℚ) {b : ℝ} (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (earlier : Fin m → Space (a + 1) → ℝ) (V : Set (Space (a + 1)))
        (hV : V ⊆ C.center.base) (hdef : GloballySubanalytic V)
        (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
        (Q : PreparedFamily V (C.preparationData earlier))
        (hne : ∀ p ∈ parameterBase V, Q.coefficient (radiusIndex n m) p ≠ 0),
        (∃ j, γ j = Q.exponent (radiusIndex n m)) →
        ∀ x ∈ preparedClockRegion C.positiveCenterPiece V,
          0 ≤ preparedScaleValue C.positiveCenterPiece Q (radiusIndex n m) x →
          preparedScaleValue C.positiveCenterPiece Q (radiusIndex n m) x < δ →
          (Q.exponent (radiusIndex n m) = 0 ∧
            preparedSlopeValue C.positiveCenterPiece Q (radiusIndex n m)
              (criticalLeadingSlot_reg n m) n x = 0) ∨
          b < preparedSlopeValue C.positiveCenterPiece Q (radiusIndex n m)
            (criticalLeadingSlot_reg n m) n x := by
  let M₀ := M / (B.radius / 4) ^ (n + 1)
  have hM₀ : 0 ≤ M₀ := div_nonneg hM (pow_nonneg (by linarith [B.radius_positive]) _)
  obtain ⟨δ, hδ, hδ1, hcutoff⟩ := exists_finite_exponent_cutoff_reg γ hn hM₀ hb
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro earlier V hV hdef hopen Q hne hlist x hx hs hsδ
  by_cases hzero : Q.exponent (radiusIndex n m) = 0
  · left
    refine ⟨hzero, ?_⟩
    simp only [preparedSlopeValue, hzero, Rat.cast_zero, zero_div, abs_zero]
  · right
    obtain ⟨j, hj⟩ := hlist
    have hq : clockBasePoint P x ∈ V := by
      simpa only [C.positiveCenterPiece_clockBasePoint] using hx.2
    have hA := C.leading_coefficient_le_of_absolute hbound (hV hq)
    have hh : |preparedEulerMultiplier C.positiveCenterPiece Q x| ≤ 1 :=
      (preparedClockPiece_multiplier_bounds C.positiveCenterPiece Q x hx).2
    have hsmall := hcutoff j (preparedEulerMultiplier C.positiveCenterPiece Q x)
      (C.coefficient (n + 1) (clockBasePoint P x))
      (preparedScaleValue C.positiveCenterPiece Q (radiusIndex n m) x)
      (by rwa [hj]) hh hA hs hsδ
    rw [hj] at hsmall
    have hleading : preparedEulerLeading C.positiveCenterPiece Q (radiusIndex n m)
        (criticalLeadingSlot_reg n m) n x =
      preparedEulerMultiplier C.positiveCenterPiece Q x *
        C.coefficient (n + 1) (clockBasePoint P x) *
          preparedScaleValue C.positiveCenterPiece Q (radiusIndex n m) x ^ n := by
      simp only [preparedEulerLeading, C.preparationData_leading_reg earlier,
        C.positiveCenterPiece_clockBasePoint]
    rw [← hleading] at hsmall
    exact slope_gt_of_small_leading_reg hb
      (preparedEulerLeading_nonzero C.positiveCenterPiece hdef hopen Q (radiusIndex n m)
        (criticalLeadingSlot_reg n m) n hne (C.preparedLeading_nonzero_reg earlier hV) hx) hsmall

end RegularCriticalBranch

theorem not_bounded_slope_of_zero_or_large_reg {ρ α b : ℝ} (hα : 0 < α)
    (hρ : ρ = 0 ∨ b < ρ) : ¬ (α ≤ ρ ∧ ρ ≤ b) := by
  rcases hρ with hzero | hlarge
  · rw [hzero]
    exact fun h => (not_le.mpr hα) h.1
  · exact fun h => (not_le.mpr hlarge) h.2

#print axioms RegularCriticalBranch.exists_prepared_retention_exclusion_reg
#print axioms not_bounded_slope_of_zero_or_large_reg

end Hilbert16.ScalarSubdivision
