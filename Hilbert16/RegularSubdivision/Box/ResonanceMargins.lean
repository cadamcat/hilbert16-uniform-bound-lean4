import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Hilbert16.Blueprint.Subdivision.Covers.ResonanceSubdivision
import Hilbert16.RegularSubdivision.BoxRegularity
/-! # Finite rate margins and assembly of resonance subdivisions -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular)

open Set Hilbert16.Blueprint

theorem finite_positive_floor_reg {I : Type*} [Fintype I] (v : I → ℝ)
    (hv : ∀ i, 0 < v i) : ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ v i := by
  classical
  suffices ∀ S : Finset I, ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ S, δ ≤ v i by
    obtain ⟨δ, hδ, hb⟩ := this Finset.univ
    exact ⟨δ, hδ, fun i => hb i (Finset.mem_univ i)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨δ, hδ, hb⟩ := ih
    refine ⟨min δ (v i), lt_min hδ (hv i), fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hb j hj)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

end Hilbert16.ScalarSubdivision
