import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.SourceData
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe

/-!
# `germ_zero_of_value_zero_n0`

One declaration of `Hilbert16.Blueprint.Elimination.ExactZeroCharts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

namespace Packages

open Elimination

end Packages

namespace Elimination

open Set Filter
open scoped Topology

/-- On a singleton ordinary space (`Space 0`), a vanishing value at `b` forces
a vanishing coefficient germ. Source: `05-elimination.tex:618–626,1038–1051`. -/
theorem germ_zero_of_value_zero_n0 {f : Space 0 → ℝ} {b : Space 0}
    (hf : AnalyticAt ℝ f b) (hfb : f b = 0) :
    realCoefficientGerm f hf = 0 := by
  rw [Subtype.ext_iff]
  exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun t => by
    have e1 : t = b := Subsingleton.elim t b
    calc ((f t : ℝ) : ℂ) = ((f b : ℝ) : ℂ) := congrArg (fun v => ((f v : ℝ) : ℂ)) e1
      _ = 0 := by rw [hfb]; exact Complex.ofReal_zero)
