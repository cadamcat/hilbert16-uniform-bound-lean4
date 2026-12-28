import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.OuterMonomialMargins
/-! # Outer factor large enough for the preparation constant -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.Blueprint

variable {d a n m : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {B : UniformBoxForm P} {θ : ℝ} {earlier : Fin m → Space (a + 1) → ℝ}

/-- After the annulus factor `α` is chosen, some far threshold `H` satisfies
`F.constant ≤ (α / 2) * H`. Apply `exists_outer_threshold` to `F.constant`
and `α`. The resulting `2 * F.constant ≤ α * H` divides by 2, and
`(α * H) / 2` is `(α / 2) * H`.
Source: 09-subdivision.tex:470–477,540–571. -/
theorem exists_positive_center_outer_factor
    (C : RegularCriticalBranch P B n θ)
    (F : FullCriticalPreparation C earlier) {α : ℝ} (hα : 0 < α) :
    ∃ H : ℝ, 1 < H ∧ F.constant ≤ (α / 2) * H := by
  obtain ⟨H, hH, hfactor⟩ := exists_outer_threshold F.constant_ge_one hα
  refine ⟨H, hH, ?_⟩
  nlinarith [hfactor]

#print axioms exists_positive_center_outer_factor

end Hilbert16.ScalarSubdivision
