import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `mixedFastChartDomain`

One declaration of `Hilbert16.Blueprint.Elimination.MixedFastCharts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- A common pole-free scalar domain sufficient for meromorphic formulas
and their finite Taylor substitution at scalar zero. The protected graph
and input contractions have no such pole inversion. -/
def mixedFastChartDomain (S : MixedSpec) (N M : ℕ) (parameterRadius : ℝ) :
    Set (MixedChartParameter S) :=
  {x | 64 * ((N : ℝ) + 1) < ‖x.1‖ ∧ -‖x.1‖ / 2 < x.1.re ∧ ‖x.2.1‖ < 1 ∧
    ‖x.2.2 - complexify S.parameterCenter‖ < parameterRadius ∧
    mixedChartPoleFree S M x.1 x.2.1 ∧ mixedChartPoleFree S M x.1 0}
