import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Sequences
import Hilbert16.Separation.Flags
import Hilbert16.Separation.HeightBlocks
/-!
Selected regimes for comparisons at every fixed exponential height.
The subsequence convention of §2, lines 17–23, is made explicit before
using distinct height blocks in the path construction at lines 324–334.
-/

open Set Filter
open scoped Topology ENNReal

namespace Hilbert16.Separation

universe u v
variable {ι : Type u} {κ : Type v} {l : Filter ι} {l' : Filter κ} {m : ℕ}

/-- Every fixed exponential tower of a divergent real input diverges. -/
theorem tendsto_exp_iterate_atTop {f : ι → ℝ} (hf : Tendsto f l atTop) (N : ℕ) :
    Tendsto (fun t => (Real.exp^[N]) (f t)) l atTop := by
  induction N with
  | zero => exact hf
  | succ N ih =>
    simpa only [Function.iterate_succ_apply', Function.comp_def] using
      Real.tendsto_exp_atTop.comp ih

end Hilbert16.Separation
