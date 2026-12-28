import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.PreparedAbsoluteComparison
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PreparedScaledRationalProfiles
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.SmallTimeArguments
import Hilbert16.ScalarSubdivision.TimeContactSelection
/-! # Bounds for the complete normalized pure-time argument tuple -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Bounded normalized coefficients bound their pure representatives as
well as the common preparation arguments. The positive scale and old
clock need no absolute bounds. Source: 09-subdivision.tex:384–401. -/
theorem scaledPreparedMonomials_bounded {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ v ∈ C, ∀ k, |R.coefficients v k| ≤ B) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ j x, x ∈ preparedClockRegion P C →
      timeArgumentWeight (preparedClockPiece P hC hopen Q)
        (scaledPreparedMonomials R Q j) (scaledPreparedPowers R Q j) x ≤ L := by
  obtain ⟨K, hK, hbound⟩ := PreparedFamily.absolute_pure_comparison Q
  let L := max 1 (K * B)
  have hL : 1 ≤ L := le_max_left _ _
  refine ⟨L, hL, fun j x hx => ?_⟩
  have hτ : 0 < Real.rpow ((preparedClockPiece P hC hopen Q).coordinate x).1
      (scaledPreparedPowers R Q j : ℝ) :=
    Real.rpow_pos_of_pos ((preparedClockPiece P hC hopen Q).positive_clock x hx) _
  rw [timeArgumentWeight, ← abs_of_pos hτ, ← abs_mul]
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp only [scaledPreparedMonomials, scaledPreparedPowers, Fin.append_left]
    exact (preparedClockPiece_bounded_arguments P hC hopen Q x hx k).trans hL
  · simp only [scaledPreparedMonomials, scaledPreparedPowers, Fin.append_right]
    have hk := hbound (scaledCoefficientSlot k) (clockBasePoint P x) hx.2
    rw [preparedClockPiece_pureRepresentative P hC hopen Q _ x hx,
      ScaledRationalScalarData.preparationData_coefficient] at hk
    exact hk.trans ((mul_le_mul_of_nonneg_left (hb _ hx.2 k)
      (zero_le_one.trans hK)).trans (le_max_right _ _))

#print axioms scaledPreparedMonomials_bounded

end Hilbert16.ScalarSubdivision
