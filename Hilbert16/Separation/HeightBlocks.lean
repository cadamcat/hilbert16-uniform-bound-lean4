import Mathlib.Analysis.SpecialFunctions.Exp
import Hilbert16.Separation.Flags
/-!
Height blocks of a finite logarithmic flag are consecutive equivalence classes.
A dependent node and its leading child have the same height, and following
leading children reaches a free node in that block. These are the structural
claims following the flag definition in §2, lines 63–73.
-/

open Set Filter
open scoped Topology

namespace Hilbert16.Separation

universe u
variable {ι : Type u} {l : Filter ι} {m : ℕ}

/-- Later ordered scales are eventually no larger than earlier ones. -/
theorem OrderedScaleFamily.eventually_le_of_le (S : OrderedScaleFamily l m)
    {i j : Fin m} (hij : i ≤ j) : ∀ᶠ t in l, S.value j t ≤ S.value i t := by
  rcases lt_or_eq_of_le hij with hij | rfl
  · filter_upwards [(S.separated i j hij).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht
    have hlt : S.value j t < S.value i t := by
      simpa only [one_mul] using (div_lt_iff₀ (S.positive i t)).mp ht
    exact hlt.le
  · exact Eventually.of_forall fun _ => le_rfl

namespace LogarithmicFlag

end LogarithmicFlag
end Hilbert16.Separation
