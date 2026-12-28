import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
/-! # Saturation cuts after actual bounded background reevaluation -/

namespace Hilbert16.Blueprint

open Filter
open scoped Topology

/-- A new actual flag obtained by bounded background reevaluation keeps
the old dependent/free logarithmic cuts. Selecting its finite height
comparisons then makes its actual subsequence saturated again.
Source: 02-flags.tex:197–259. -/
def BoundedBackgroundCutStatement : Prop :=
  ∀ (m k : ℕ) (F : FlagSignature m k) (A : FlagSequence F), Saturated A →
    ∀ (V : RealBackgroundVariation A) (B : FlagSequence F) (M : ℝ), 0 ≤ M →
      (∀ q i, |B.background q i| ≤ M) →
      (∀ q, B.scale q = V.scale q (B.background q)) →
      ∀ (i j : Fin m), i ∉ Set.range F.freeNode → j ∈ Set.range F.freeNode →
        SameHeight B i j → i < j ∧
          Tendsto (fun q => Real.log (B.scale q j) / Real.log (B.scale q i)) atTop (𝓝 0)

end Hilbert16.Blueprint
