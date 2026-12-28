import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
/-! # Absolute bounds for every prepared pure representative -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

/-- The same reciprocal unit bound controls every pure representative,
including signed data and nonzero time powers.
Source: 09-subdivision.tex:384–401. -/
theorem PreparedFamily.absolute_pure_comparison {a N : ℕ}
    {C : Set (Space (a + 1))} {f : Fin N → Space (a + 1) → ℝ}
    (Q : PreparedFamily C f) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ i v, v ∈ C →
      |PreparedFamily.pureRepresentative Q i v| ≤ K * |f i v| := by
  obtain ⟨K, hK, hunit⟩ := PreparedFamily.unit_bounds Q
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  refine ⟨K, hK, fun i v hv => ?_⟩
  let y : Space Q.argumentCount := fun j => Q.argumentCoefficient j (Fin.init v) *
    Real.rpow |v (Fin.last a) - Q.center (Fin.init v)| (Q.argumentExponent j : ℝ)
  have hy : y ∈ argumentCube Q.argumentCount := Q.boundedArguments v hv
  have hu := (hunit i y hy).1
  have hupos : 0 < Q.unit i y := (inv_pos.mpr hKpos).trans_le hu
  have hrepr : f i v = PreparedFamily.pureRepresentative Q i v * Q.unit i y :=
    Q.representation i v hv
  have hm : |PreparedFamily.pureRepresentative Q i v| * K⁻¹ ≤ |f i v| := by
    rw [hrepr, abs_mul, abs_of_pos hupos]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  calc
    |PreparedFamily.pureRepresentative Q i v| =
        K * (|PreparedFamily.pureRepresentative Q i v| * K⁻¹) := by
      field_simp
    _ ≤ K * |f i v| := mul_le_mul_of_nonneg_left hm hKpos.le

#print axioms PreparedFamily.absolute_pure_comparison

end Hilbert16.ScalarSubdivision
