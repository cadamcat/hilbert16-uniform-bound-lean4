import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
/-!
# The room of a cutoff is open
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. The set is an intersection of four strict inequalities between continuous
functions of `x` (`norm`, `Complex.re`, projections, subtraction of a constant):
`isOpen_lt` and `IsOpen.inter`. -/
/-- The room of a cutoff is open. -/
theorem fastBaseDomain_isOpen (S : MixedSpec) (N : ℕ) (ρ : ℝ) :
    IsOpen (fastBaseDomain S N ρ) := by
  have h1 : IsOpen {x : MixedChartParameter S | 64 * ((N : ℝ) + 1) < ‖x.1‖} :=
    isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
  have h2 : IsOpen {x : MixedChartParameter S | -‖x.1‖ / 2 < x.1.re} :=
    isOpen_lt (((continuous_norm.comp continuous_fst).neg).div_const 2)
      (Complex.continuous_re.comp continuous_fst)
  have h3 : IsOpen {x : MixedChartParameter S | ‖x.2.1‖ < 1} :=
    isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const
  have h4 : IsOpen {x : MixedChartParameter S | ‖x.2.2 - complexify S.parameterCenter‖ < ρ} :=
    isOpen_lt (((continuous_snd.comp continuous_snd).sub continuous_const).norm) continuous_const
  have h_eq : fastBaseDomain S N ρ =
      {x | 64 * ((N : ℝ) + 1) < ‖x.1‖} ∩
      ({x | -‖x.1‖ / 2 < x.1.re} ∩
      ({x | ‖x.2.1‖ < 1} ∩
      {x | ‖x.2.2 - complexify S.parameterCenter‖ < ρ})) := rfl
  rw [h_eq]
  exact h1.inter (h2.inter (h3.inter h4))

end Hilbert16.MixedLayers
