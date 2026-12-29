import Hilbert16.ScalarSubdivision.StatePureArgumentSplit
import Hilbert16.ScalarSubdivision.PreparedRationalClockFactor
/-! # Exact pure-time profile representation of prepared rational scalar fields -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

def preparedRationalSplitMap {s : ℕ}
    {U : Fin (((M + 1) + (q + 1)) + 1) → Space s → ℝ} (E : RealComplexStrongUnits U)
    (σ : ℝ) (r : Fin (s + ((M + 1) + (q + 1))) → ℚ)
    (z : ComplexSpace ((s + ((M + 1) + (q + 1))) + (s + ((M + 1) + (q + 1))) + 1)) :
    ComplexSpace ((M + 1) + (q + 1) + 1) :=
  preparedRationalCoefficientMap E σ (statePureArgumentMap r z)

theorem preparedRationalSplitMap_analytic {s : ℕ}
    {U : Fin (((M + 1) + (q + 1)) + 1) → Space s → ℝ} (E : RealComplexStrongUnits U)
    (σ : ℝ) (r : Fin (s + ((M + 1) + (q + 1))) → ℚ) :
    AnalyticOnNhd ℂ (preparedRationalSplitMap E σ r)
      {z | preparedRationalUnitArguments (statePureArgumentMap r z) ∈ E.domain} := by
  intro z hz
  exact (preparedRationalCoefficientMap_analytic E σ _ hz).comp (statePureArgumentMap_analytic r z)

theorem preparedRationalSplitMap_real {s : ℕ}
    {U : Fin (((M + 1) + (q + 1)) + 1) → Space s → ℝ} (E : RealComplexStrongUnits U)
    (σ : ℝ) (r : Fin (s + ((M + 1) + (q + 1))) → ℚ)
    (x : Space ((s + ((M + 1) + (q + 1))) + (s + ((M + 1) + (q + 1))) + 1))
    (hx : preparedRationalUnitArguments (statePureArgumentMap r (complexify x)) ∈ E.domain) :
    preparedRationalSplitMap E σ r (complexify x) =
      complexify (preparedRationalRealMap U σ (statePureArgumentMap r x)) := by
  unfold preparedRationalSplitMap
  rw [statePureArgumentMap_complexify] at hx ⊢
  exact preparedRationalCoefficientMap_real E σ _ hx

end Hilbert16.ScalarSubdivision
