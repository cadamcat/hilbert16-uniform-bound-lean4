import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Normalization
/-! # Negative coefficients at the last zero prefix -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint

/-- A negative last coordinate after a zero prefix has zero coefficient in
a positive paired array. Apply `exponentOfCoordinates_lt_of_first_difference`
at `Fin.last d`, with all preceding coordinates zero, and then positivity.
Source: `04-calculus.tex:494–537`. -/
theorem terminal_negative_coefficient {d n : ℕ} {b : Space n}
    (array : PairedArray (d + 1) n b) (positive : array.IsPositive)
    (sign : Bool) (a : ℝ) (ha : a < 0) :
    (array sign).coeff (exponentOfCoordinates (d + 1) (Fin.snoc (0 : Space d) a)) = 0 := by
  have hlt : exponentOfCoordinates (d + 1) (Fin.snoc (0 : Space d) a) < 0 := by
    rw [← exponentOfCoordinates_zero (d + 1)]
    apply exponentOfCoordinates_lt_of_first_difference (Fin.snoc (0 : Space d) a) 0 (Fin.last d)
    · intro i hi
      have hi_eq : i = Fin.castSucc ⟨i.val, hi⟩ := Fin.ext rfl
      rw [hi_eq, Fin.snoc_castSucc]
      rfl
    · rw [Fin.snoc_last]
      exact ha
  exact positive sign _ hlt

end Hilbert16.AnalyticOperations
