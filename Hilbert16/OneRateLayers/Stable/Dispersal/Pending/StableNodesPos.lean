import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.LayerNodesPos
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
/-!
# A stable flag map has a node

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {a : ℕ} {K : ScalarKernel a} {C : StableCertificate K S}

/- Proof sketch. `A.large_clock_regime` for `.layer` gives `(A.clockExpression 0).IsPrimary`, so it is `.primary r` with `r : Fin A.primaryCount`; `(A.primary r).positive_leading` gives some `i : Fin m`, hence `0 < m` (`Fin.pos i`). -/
/-- The flag signature of a stable flag map has at least one node. -/
theorem stableMap_nodes_pos (A : PrimitiveFlagMap (.stable S C) D) : 0 < m := by
  have hprimary : (A.clockExpression 0).IsPrimary := A.large_clock_regime.1
  obtain ⟨r, hr⟩ : ∃ r, A.clockExpression 0 = .primary r := by
    cases hc : A.clockExpression 0 with
    | primary r => exact ⟨r, rfl⟩
    | ordinary value =>
        rw [hc] at hprimary
        change False at hprimary
        exact False.elim hprimary
  obtain ⟨i, _, _⟩ := (A.primary r).positive_leading
  exact Fin.pos i

end Hilbert16.OneRateLayers
