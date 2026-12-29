import Hilbert16.Retest.IncrementAlphabet
import Hilbert16.Retest.ImplicitWeights
/-!
# Positive increments for successive analytic Taylor substitutions

A successive coordinate increment is the induced ordinary-chart increment
plus the actual Taylor extraction of its previous positive increment array.
Both terms have positive support in one locally finite seed semigroup.
Restoring the ordinary coordinate gives the exact successive coordinate
image, with no new choice of ordinary base value.
-/

noncomputable section

namespace Hilbert16.Retest

universe u

variable {Context : Type u} {c d e : OrdinaryChart Context} {n : ℕ}

namespace OrdinaryChartMap

/-- Adding nonnegative increment exponents cannot remove strict
positivity of any surviving raw-array Taylor coefficient. -/
theorem taylorTransportHom_support_positive (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (a : CoefficientArray n (ChartGerm d))
    (ha : ∀ g ∈ Function.support a.coeff, 0 < g) :
    ∀ g ∈ Function.support (φ.taylorTransportHom Δ a).coeff, 0 < g := by
  intro g hg
  rcases φ.support_taylorTransportHom_subset Δ a hg with ⟨raw, hr, inc, hi, rfl⟩
  exact add_pos_of_pos_of_nonneg (ha raw hr)
    (nonneg_of_mem_positiveClosure Δ.support_positive hi)

/-- The actual coordinate increments for two successive nonzero Taylor
substitutions: ordinary-chart variation plus extracted old increments. -/
def composeTaylorIncrements (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (χ : OrdinaryChartMap d e)
    (Θ : PositiveChartIncrements n d e) : PositiveChartIncrements n c e where
  value i := (φ.taylorIncrements Δ χ).value i + φ.taylorTransportHom Δ (Θ.value i)
  positive i g hg := by
    change g ∈ Function.support
      ((φ.taylorIncrements Δ χ).value i + φ.taylorTransportHom Δ (Θ.value i)).coeff at hg
    rw [CoefficientArray.coeff_add] at hg
    rcases Function.support_add _ _ hg with hleft | hright
    · exact (φ.taylorIncrements Δ χ).positive i g hleft
    · exact φ.taylorTransportHom_support_positive Δ (Θ.value i) (Θ.positive i) g hright

/-- The composite family uses exactly the sum of its two constructed
coordinate arrays, with all collisions retained in their addition. -/
@[simp]
theorem composeTaylorIncrements_value (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (χ : OrdinaryChartMap d e)
    (Θ : PositiveChartIncrements n d e) (i : Fin e.dimension) :
    (φ.composeTaylorIncrements Δ χ Θ).value i =
      (φ.taylorIncrements Δ χ).value i + φ.taylorTransportHom Δ (Θ.value i) := rfl

/-- A zero old increment family recovers exactly the previously
constructed ordinary-chart induced increments. -/
@[simp]
theorem composeTaylorIncrements_zero (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (χ : OrdinaryChartMap d e) :
    φ.composeTaylorIncrements Δ χ (0 : PositiveChartIncrements n d e) =
      φ.taylorIncrements Δ χ := by
  apply PositiveChartIncrements.ext
  funext i
  change (φ.taylorIncrements Δ χ).value i + φ.taylorTransportHom Δ 0 = _
  rw [map_zero, add_zero]

end OrdinaryChartMap

end Hilbert16.Retest
