import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagContours.Slice
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.ChartRooms
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # A continued logarithm mark covering all chart bands -/

set_option autoImplicit false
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

/-- Every late controlled band lies in the same continued inversion
region. The lower root edge has the usual bound by the reciprocal rate.
Source: `02-flags.tex:581–634,656–657`, `04-calculus.tex:46–77,141–158`. -/
theorem chartRoom_continued_inversion_bounds {P : FreePath F}
    (G : AngularGeometry P) {D₀ : BandDetermination P}
    (hdet : ∀ sign j, G.determination sign j = D₀)
    (hlow : ∀ sign (j : Fin m), j.val = 0 → ∀ u, G.commonStart < u →
      -(1 / P.rate j u) ≤ (G.room sign j).lower u)
    {sign : Bool} {j : Fin m} {z : ℂ} (inside : z ∈ (G.room sign j).domain)
    (late : G.commonStart < z.re) (smallError : G.error.value z.re < 1 / 4)
    (rate : 4 ≤ P.rate j z.re) :
    |z.im| < Real.pi / 2 ∧ |(Complex.exp z).im| < Real.pi := by
  let t := signedHeight sign z
  have height : |z.im| = |t| := by
    simp [t, signedHeight, abs_mul, abs_lateralSign]
  have heightPoint : atHeight sign z.re t ∈ (G.room sign j).domain := by
    simpa only [t, atHeight_signedHeight] using inside
  have ratePositive : 0 < P.rate j z.re := by linarith
  have scaled : |t| * P.rate j z.re < 2 * Real.pi / 3 := by
    by_cases positive : 0 < t
    · have h := room_height_lt G hdet sign j late (by linarith) positive heightPoint
      rw [abs_of_pos positive]
      nlinarith [mul_pos positive ratePositive, Real.pi_pos]
    · have nonpositive : t ≤ 0 := le_of_not_gt positive
      have root : j.val = 0 := by
        by_contra later
        have jpos := Nat.pos_of_ne_zero later
        have lower := G.entering_boundary sign j jpos z.re late
        have prevStart : (G.room sign ⟨j.val - 1, by omega⟩).start < z.re := by
          rw [G.common_start]
          exact late
        have collar := (G.room sign ⟨j.val - 1, by omega⟩).collar_small z.re prevStart
        have edge := inside.2.1
        change (G.room sign j).lower z.re < t at edge
        rw [lower] at edge
        linarith [collar.1, collar.2]
      have ht : -(1 / P.rate j z.re) < t := (hlow sign j root z.re late).trans_lt inside.2.1
      have hm := mul_lt_mul_of_pos_right ht ratePositive
      have heq : -(1 / P.rate j z.re) * P.rate j z.re = -1 := by
        field_simp
      rw [heq] at hm
      rw [abs_of_nonpos nonpositive]
      nlinarith [Real.pi_gt_three]
  have scaled' : |z.im| * P.rate j z.re < 2 * Real.pi / 3 := height.symm ▸ scaled
  have exponential := exp_le_rate G sign j late
  constructor
  · have h := mul_le_mul_of_nonneg_left rate (abs_nonneg z.im)
    nlinarith [Real.pi_pos]
  · rw [Complex.exp_im, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h := mul_le_mul exponential (Real.abs_sin_le_abs (x := z.im)) (abs_nonneg _)
      ratePositive.le
    linarith [Real.pi_pos]

#print axioms continuedFreeMark_at_chartInput
#print axioms chartRoom_continued_inversion_bounds

end Hilbert16.FramePolynomial.ChartRoomAssembly
