import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAtlas.OrdinaryBackgroundScale
/-!
# Prescribed ordinary backgrounds on the same scales

Only dependent nodes read their backgrounds in the flag equations. A
continuous ordinary background vector with the same dependent values
therefore gives a flag with exactly the original positive scales.
Source: 02-flags.tex:25–49.
-/

noncomputable section

namespace Hilbert16.TerminalAtlas

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Keep every scale and dependent equation while using the prescribed
ordinary background vector at all nodes, including free nodes. -/
def ordinaryBackgroundFlag {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    (A : FlagSequence F) (ordinary : ℕ → Space n)
    (hlimit : Tendsto ordinary atTop (𝓝 b))
    (background : Space n → Space m) (hcontinuous : ContinuousAt background b)
    (hdependent : ∀ q i, i ∉ Set.range F.freeNode →
      A.background q i = background (ordinary q) i) : FlagSequence F where
  scale := A.scale
  positive := A.positive
  diverges := A.diverges
  hierarchy := A.hierarchy
  background := fun q => background (ordinary q)
  backgroundLimit := background b
  background_converges := hcontinuous.tendsto.comp hlimit
  exact_dependency := by
    intro q i hi
    rw [← hdependent q i hi]
    exact A.exact_dependency q i hi

end Hilbert16.TerminalAtlas
