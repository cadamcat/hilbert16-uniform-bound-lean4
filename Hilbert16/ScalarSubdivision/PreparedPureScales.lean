import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
import Hilbert16.ScalarSubdivision.ShiftedPureStateScaling
/-! # Exact pure scales and coefficient signs on prepared clock cells -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

variable {a N : ℕ} {C : Set (Space (a + 1))}
  {f : Fin N → Space (a + 1) → ℝ}

namespace PreparedFamily

def clockScale (Q : PreparedFamily C f) (i : Fin N) : Space a → ℝ → ℝ :=
  shiftedPureScale (Q.coefficient i) Q.center Q.side (Q.exponent i)

theorem pureRepresentative_eq_clockScale (Q : PreparedFamily C f) (i : Fin N)
    {q : Space (a + 1)} (hq : q ∈ C) :
    pureRepresentative Q i q = clockScale Q i (Fin.init q) (q (Fin.last a)) := by
  unfold pureRepresentative clockScale shiftedPureScale
  rw [signed_distance Q q hq]

theorem datum_sign (Q : PreparedFamily C f) (i : Fin N)
    {q : Space (a + 1)} (hq : q ∈ C) :
    (0 ≤ f i q ↔ 0 ≤ Q.coefficient i (Fin.init q)) ∧
      (0 < f i q ↔ 0 < Q.coefficient i (Fin.init q)) ∧
      (f i q = 0 ↔ Q.coefficient i (Fin.init q) = 0) := by
  have hgap : 0 < |q (Fin.last a) - Q.center (Fin.init q)| := by
    rw [← signed_distance Q q hq]
    exact Q.centerSign q hq
  have hpow : 0 < Real.rpow |q (Fin.last a) - Q.center (Fin.init q)| (Q.exponent i : ℝ) :=
    Real.rpow_pos_of_pos hgap _
  obtain ⟨W, _, hcube, hu⟩ := Q.unitNeighborhood
  have hunit := (hu i).2 _ (hcube (Q.boundedArguments q hq))
  rw [Q.representation i q hq]
  exact ⟨by simpa only [mul_nonneg_iff_of_pos_right hunit,
      mul_nonneg_iff_of_pos_right hpow],
    by simpa only [mul_pos_iff_of_pos_right hunit, mul_pos_iff_of_pos_right hpow],
    by simp only [mul_eq_zero, ne_of_gt hunit, ne_of_gt hpow, or_false]⟩

theorem coefficient_nonnegative (Q : PreparedFamily C f) (i : Fin N)
    (hf : ∀ q ∈ C, 0 ≤ f i q) :
    ∀ p ∈ parameterBase C, 0 ≤ Q.coefficient i p := by
  rintro p ⟨t, ht⟩
  simpa only [Fin.init_snoc] using (datum_sign Q i ht).1.mp (hf _ ht)

/-- The zero/nonzero alternative of preparation gives a whole-cell
positive scale, including all parameter fibers of smaller dimension.
Source: 09-subdivision.tex:433–470. -/
theorem nonnegative_dichotomy (Q : PreparedFamily C f) (i : Fin N)
    (hf : ∀ q ∈ C, 0 ≤ f i q) :
    (∀ q ∈ C, f i q = 0) ∨
      ((∀ p ∈ parameterBase C, 0 < Q.coefficient i p) ∧
        ∀ q ∈ C, 0 < f i q ∧
          0 < clockScale Q i (Fin.init q) (q (Fin.last a))) := by
  rcases Q.coefficientZero i with hz | hne
  · left
    intro q hq
    apply (datum_sign Q i hq).2.2.mpr
    exact hz _ ⟨q (Fin.last a), by simpa only [Fin.snoc_init_self] using hq⟩
  · right
    have hpos : ∀ p ∈ parameterBase C, 0 < Q.coefficient i p := fun p hp =>
      lt_of_le_of_ne (coefficient_nonnegative Q i hf p hp) (Ne.symm (hne p hp))
    refine ⟨hpos, fun q hq => ?_⟩
    have hp : Fin.init q ∈ parameterBase C :=
      ⟨q (Fin.last a), by simpa only [Fin.snoc_init_self] using hq⟩
    exact ⟨(datum_sign Q i hq).2.1.mpr (hpos _ hp),
      mul_pos (hpos _ hp) (Real.rpow_pos_of_pos (Q.centerSign q hq) _)⟩

end PreparedFamily

#print axioms PreparedFamily.pureRepresentative_eq_clockScale
#print axioms PreparedFamily.datum_sign
#print axioms PreparedFamily.coefficient_nonnegative
#print axioms PreparedFamily.nonnegative_dichotomy

end Hilbert16.ScalarSubdivision
