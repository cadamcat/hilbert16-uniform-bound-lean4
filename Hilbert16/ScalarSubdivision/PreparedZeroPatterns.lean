import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
/-! # Zero patterns of prepared data on individual cells -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

theorem PreparedFamily.datum_zero_iff {a N : ℕ} {C : Set (Space (a + 1))}
    {f : Fin N → Space (a + 1) → ℝ} (Q : PreparedFamily C f)
    (i : Fin N) (z : Space (a + 1)) (hz : z ∈ C) :
    f i z = 0 ↔ Q.coefficient i (Fin.init z) = 0 := by
  have hd : z (Fin.last a) - Q.center (Fin.init z) ≠ 0 := by
    intro heq
    have h := Q.centerSign z hz
    rw [heq, mul_zero] at h
    exact lt_irrefl 0 h
  have hpow : 0 < Real.rpow |z (Fin.last a) - Q.center (Fin.init z)| (Q.exponent i : ℝ) :=
    Real.rpow_pos_of_pos (abs_pos.mpr hd) (Q.exponent i : ℝ)
  have hargs := Q.boundedArguments z hz
  obtain ⟨W, _, hcube, hu⟩ := Q.unitNeighborhood
  have hunit := (hu i).2 _ (hcube hargs)
  rw [Q.representation i z hz]
  simp only [mul_eq_zero, ne_of_gt hpow, ne_of_gt hunit, or_false]

end Hilbert16.ScalarSubdivision
