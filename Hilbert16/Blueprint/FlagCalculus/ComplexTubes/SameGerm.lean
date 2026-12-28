import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial

/-!
# `ComplexTubeRoot.same_germ`

One declaration of `Hilbert16.Blueprint.FlagCalculus.ComplexTubes`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

namespace Packages

end Packages

/-- Different working Taylor orders identify the same independent germ
when they use the same old equation and comparison tube. -/
theorem ComplexTubeRoot.same_germ {p q N M : ℕ} {P : ComplexTubeEquation p q}
    {T : ComplexTubeTrial P N} {U : ComplexTubeTrial P M}
    (B : ComplexTubeRoot T) (D : ComplexTubeRoot U) {y : ComplexSpace p}
    (hy : y ∈ P.sourceDomain) : B.value =ᶠ[𝓝 y] D.value := by
  filter_upwards [P.source_open.mem_nhds hy] with z hz
  exact D.unique z hz (B.value z) (B.room z hz) (B.equation z hz)
