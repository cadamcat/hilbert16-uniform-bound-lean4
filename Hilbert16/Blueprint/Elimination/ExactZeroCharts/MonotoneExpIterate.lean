import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.SourceData
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe

/-!
# `monotone_exp_iterate'`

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

theorem monotone_exp_iterate' (N : ℕ) :
    Monotone (fun t : ℝ => (Real.exp^[N]) t) := by
  induction N with
  | zero => exact monotone_id
  | succ n ih =>
    have e : (fun t : ℝ => (Real.exp^[n.succ]) t) =
        Real.exp ∘ (fun t => (Real.exp^[n]) t) := by
      funext t; simp only [Function.iterate_succ_apply', Function.comp_apply]
    rw [e]
    exact Real.exp_monotone.comp ih
