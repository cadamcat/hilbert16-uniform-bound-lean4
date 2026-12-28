import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartDomain
import Hilbert16.OneRateLayers.PathSupply.Context
/-!
# Chart logarithms along a selected path

Where the free logarithms of the first band have imaginary parts in `(-π, π)`,
the principal chart logarithms at the chart input are the chart determination
along the path. On later bands the path determination of the chart recovers
the path parameter from the smallest free scale `exp (exp z)` when
`|Im z| < π/2` and `|Im exp z| < π`, and then agrees with the chart
determination as well.

Source: `02-flags.tex:338–364`; `04-calculus.tex:141–173`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/-- The points of a band where the chart determination of the band lift is the
path's chart determination. -/
def ChartLogRegion (P : FreePath F) (j : Fin m) (z : ℂ) : Prop :=
  (j.val = 0 → ∀ l, |(P.freeLog z l).im| < Real.pi) ∧
    (j.val ≠ 0 → |z.im| < Real.pi / 2 ∧ |(Complex.exp z).im| < Real.pi)

theorem chartInput_free (P : FreePath F) (f : ℂ → ComplexSpace n) (z : ℂ) (l : Fin k) :
    chartInput P f z (Fin.natAdd n l) = Complex.exp (P.freeLog z l) := by
  simp [chartInput]

theorem complexOrdinaryPart_chartInput (P : FreePath F) (f : ℂ → ComplexSpace n) (z : ℂ) :
    complexOrdinaryPart (chartInput P f z) = f z := by
  funext j
  simp [complexOrdinaryPart, chartInput]

private theorem exp_mem_slitPlane_of_abs_im {w : ℂ} (h : |w.im| < Real.pi) :
    Complex.exp w ∈ Complex.slitPlane :=
  Complex.expOpenPartialHomeomorph.map_source ⟨(abs_lt.1 h).1, (abs_lt.1 h).2⟩

private theorem log_exp_of_abs_im {w : ℂ} (h : |w.im| < Real.pi) :
    Complex.log (Complex.exp w) = w :=
  Complex.log_exp (abs_lt.1 h).1 (abs_lt.1 h).2.le

/-- On the chart log region the chart logarithms of the band lift at the chart
input are defined and equal the chart determination. -/
theorem flagLogarithms_chartInput (E : FlagChartExtension C) (P : FreePath F)
    (f : ℂ → ComplexSpace n) {U : Set ℂ} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (hsmall : ∀ z ∈ P.domain, P.freeLog z (pathSmallestFree P) = Complex.exp z)
    {j : Fin m} {z : ℂ} (hz : z ∈ chartDomain E P f U) (hreg : ChartLogRegion P j z) :
    chartInput P f z ∈ flagLogDomain E (flagBandLift P j) ∧
      ∀ i, flagLogarithms E (flagBandLift P j) (chartInput P f z) i =
        (chartDetermination E P f U hU hf).logarithm i z := by
  have hord : complexOrdinaryPart (chartInput P f z) ∈ E.domain := by
    rw [complexOrdinaryPart_chartInput]; exact hz.2.2
  by_cases hj : j.val = 0
  · have hl := hreg.1 hj
    have hlift : flagBandLift P j = none := if_pos hj
    have hfree : flagFreeLog (n := n) (none : FlagLift F) (chartInput P f z) = P.freeLog z := by
      funext l
      change Complex.log (chartInput P f z (Fin.natAdd n l)) = _
      rw [chartInput_free, log_exp_of_abs_im (hl l)]
    refine ⟨?_, fun i => ?_⟩
    · rw [hlift]
      refine ⟨fun l => ?_, hord⟩
      rw [chartInput_free]
      exact exp_mem_slitPlane_of_abs_im (hl l)
    · rw [hlift]
      change flagLogVector F (E.background (complexOrdinaryPart (chartInput P f z)))
        (flagFreeLog (none : FlagLift F) (chartInput P f z)) i = _
      rw [hfree, complexOrdinaryPart_chartInput]
      rfl
  · obtain ⟨him, hexp⟩ := hreg.2 hj
    have hlift : flagBandLift P j = some P := if_neg hj
    have hs : chartInput P f z (Fin.natAdd n (pathSmallestFree P)) =
        Complex.exp (Complex.exp z) := by
      rw [chartInput_free, hsmall z hz.1]
    have him' : |z.im| < Real.pi := lt_trans him (by linarith [Real.pi_pos])
    have hlog1 : Complex.log (chartInput P f z (Fin.natAdd n (pathSmallestFree P))) =
        Complex.exp z := by
      rw [hs, log_exp_of_abs_im hexp]
    have hslow : pathSlowCoordinate P (chartInput P f z) = z := by
      unfold pathSlowCoordinate
      rw [hlog1, log_exp_of_abs_im him']
    have hratio : ∀ l, chartInput P f z (Fin.natAdd n l) /
        Complex.exp (P.freeLog (pathSlowCoordinate P (chartInput P f z)) l) = 1 := by
      intro l
      rw [hslow, chartInput_free]
      exact div_self (Complex.exp_ne_zero _)
    have hfree : flagFreeLog (some P) (chartInput P f z) = P.freeLog z := by
      funext l
      change P.freeLog (pathSlowCoordinate P (chartInput P f z)) l +
        Complex.log (chartInput P f z (Fin.natAdd n l) /
          Complex.exp (P.freeLog (pathSlowCoordinate P (chartInput P f z)) l)) = _
      rw [hratio l, Complex.log_one, add_zero, hslow]
    refine ⟨?_, fun i => ?_⟩
    · rw [hlift]
      refine ⟨⟨?_, ?_, ?_, fun l => ?_⟩, hord⟩
      · rw [hs]; exact exp_mem_slitPlane_of_abs_im hexp
      · rw [hlog1]; exact exp_mem_slitPlane_of_abs_im him'
      · rw [hslow]; exact hz.1
      · rw [hratio l]; exact Complex.one_mem_slitPlane
    · rw [hlift]
      change flagLogVector F (E.background (complexOrdinaryPart (chartInput P f z)))
        (flagFreeLog (some P) (chartInput P f z)) i = _
      rw [hfree, complexOrdinaryPart_chartInput]
      rfl

end Hilbert16.OneRateLayers.PathSupply
