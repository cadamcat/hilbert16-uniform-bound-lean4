import Hilbert16.Blueprint.Elimination.Normalization.TendstoRegimeValue
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PreparedRouteWidthQuotient
/-! # The width selected by the lower visible monomial -/

noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.FlagSequences Hilbert16.CleanRoom.PacketFormula
open scoped Topology

/-- Dividing the positive leading exponent by the fixed even order and
inserting zero coefficients leaves it strictly positive.
Source: `05-elimination.tex:750–759`. -/
theorem prepared_center_width_exponent_pos {m M : ℕ} (e : Fin m ↪o Fin M)
    (ν : FlagExponent m) (strict : 0 < ν) (l : ℕ) (hl : 0 < l) :
    0 < exponentOfCoordinates M
      (extendScaleCoefficient e ((1 / (2 * (l : ℝ))) • exponentCoordinates m ν)) := by
  classical
  let β := exponentCoordinates m ν
  let support := Finset.univ.filter fun i => β i ≠ 0
  have nonempty : support.Nonempty := by
    by_contra empty
    have zero : β = 0 := by
      funext i
      by_contra hi
      exact empty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    exact strict.ne' (by rw [← exponentOfCoordinates_coordinates m ν, ← show β = exponentCoordinates m ν from rfl,
      zero, exponentOfCoordinates_zero])
  let j := support.min' nonempty
  have before (i : Fin m) (hi : i < j) : β i = 0 := by
    by_contra different
    exact (not_le_of_gt hi) (support.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, different⟩))
  have hj : 0 < β j := by
    rcases lt_or_gt_of_ne (Finset.mem_filter.mp (support.min'_mem nonempty)).2 with negative | positive
    · have opposed := exponentOfCoordinates_lt_of_first_difference β (0 : Space m) j before negative
      rw [exponentOfCoordinates_zero] at opposed
      exact (lt_asymm strict (by simpa only [β, exponentOfCoordinates_coordinates] using opposed)).elim
    · exact positive
  let c : ℝ := 1 / (2 * (l : ℝ))
  have hc : 0 < c := by dsimp [c]; positivity
  let γ := c • β
  have early (i : Fin m) (hi : i < j) : γ i = 0 := by
    simp only [γ, Pi.smul_apply, smul_eq_mul, before i hi, mul_zero]
  have first : 0 < extendScaleCoefficient e γ (e j) := by
    simpa only [extendScaleCoefficient_old, γ, Pi.smul_apply, smul_eq_mul] using mul_pos hc hj
  rw [← exponentOfCoordinates_zero M]
  exact exponentOfCoordinates_lt_of_first_difference 0 (extendScaleCoefficient e γ) (e j)
    (fun i hi => (extendScaleCoefficient_before e γ j early i hi).symm) first

end Hilbert16.CleanRoom.Route
