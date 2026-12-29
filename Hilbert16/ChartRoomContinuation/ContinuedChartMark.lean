import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.OneRateLayers.PathSupply.ChartRooms
/-! # A continued logarithm mark covering all chart bands -/

noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.FlagContours Hilbert16.OneRateLayers
  Hilbert16.OneRateLayers.PathSupply

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- On the strip where both principal inversions of the smallest free
scale recover the parameter, the continued mark has the path logarithms.
Source: `02-flags.tex:288–364`, `04-calculus.tex:141–158`. -/
theorem continuedFreeMark_at_chartInput (P : FreePath F) (f : ℂ → ComplexSpace n)
    {z : ℂ} (inside : z ∈ P.domain)
    (hsmall : P.freeLog z (pathSmallestFree P) = Complex.exp z)
    (angle : |z.im| < Real.pi / 2) (smallest : |(Complex.exp z).im| < Real.pi) :
    chartInput P f z ∈ flagFreeLogDomain (some P) ∧
      flagFreeLog (some P) (chartInput P f z) = P.freeLog z := by
  have coordinate : chartInput P f z (Fin.natAdd n (pathSmallestFree P)) =
      Complex.exp (Complex.exp z) := by
    rw [chartInput_free, hsmall]
  have angle' : |z.im| < Real.pi := angle.trans (by linarith [Real.pi_pos])
  have first : Complex.log (chartInput P f z (Fin.natAdd n (pathSmallestFree P))) =
      Complex.exp z := by
    rw [coordinate, Complex.log_exp (abs_lt.mp smallest).1 (abs_lt.mp smallest).2.le]
  have parameter : pathSlowCoordinate P (chartInput P f z) = z := by
    unfold pathSlowCoordinate
    rw [first, Complex.log_exp (abs_lt.mp angle').1 (abs_lt.mp angle').2.le]
  have ratio (i : Fin k) : chartInput P f z (Fin.natAdd n i) /
      Complex.exp (P.freeLog (pathSlowCoordinate P (chartInput P f z)) i) = 1 := by
    rw [parameter, chartInput_free, div_self (Complex.exp_ne_zero _)]
  constructor
  · refine ⟨?_, ?_, parameter.symm ▸ inside, fun i => ?_⟩
    · rw [coordinate]
      exact Complex.expOpenPartialHomeomorph.map_source (abs_lt.mp smallest)
    · rw [first]
      exact Complex.expOpenPartialHomeomorph.map_source (abs_lt.mp angle')
    · rw [ratio]
      exact Complex.one_mem_slitPlane
  · funext i
    change P.freeLog (pathSlowCoordinate P (chartInput P f z)) i +
      Complex.log (chartInput P f z (Fin.natAdd n i) /
        Complex.exp (P.freeLog (pathSlowCoordinate P (chartInput P f z)) i)) = P.freeLog z i
    rw [ratio, Complex.log_one, add_zero, parameter]

end Hilbert16.FramePolynomial.ChartRoomAssembly
