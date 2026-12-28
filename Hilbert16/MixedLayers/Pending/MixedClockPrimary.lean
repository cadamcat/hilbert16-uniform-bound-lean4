import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.TerminalRecipe
/-!
# Both clocks of a mixed substitution are primary
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- An `IsPrimary` clock expression is one of the retained primary combinations. -/
private theorem clockExpression_primary_of_isPrimary {D : RealFlagCoordinates F n b} {r : ℕ}
    {primary : Fin r → PrimaryCombination D} {e : ClockExpression D r primary} (h : e.IsPrimary) :
    ∃ i, e = .primary i := by
  cases e with
  | primary i => exact ⟨i, rfl⟩
  | ordinary _ => exact False.elim h

/- Proof sketch. `A.large_clock_regime` in the `.mixed` case is `(A.clockExpression 0).IsPrimary ∧ (A.clockExpression 1).IsPrimary ∧ _` (reduce with `change` / `simp only`, as in `layer_clock_primary`, `OneRateLayers/Pending/LayerClockPrimary.lean`). `fin_cases j`; in each case split on `A.clockExpression j`: `.ordinary` contradicts `IsPrimary` (`False`), `.primary r` gives `⟨r, rfl⟩`. -/
/-- Both clocks of a mixed flag substitution are retained primary combinations.
Source: `08-mixed.tex:1–30,41–52`. -/
theorem mixed_clock_primary {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
    {D : RealFlagCoordinates F n b} (A : PrimitiveFlagMap (.mixed S C) D) (j : Fin 2) :
    ∃ r, A.clockExpression j = .primary r := by
  have h0 : (A.clockExpression 0).IsPrimary := A.large_clock_regime.1
  have h1 : (A.clockExpression 1).IsPrimary := A.large_clock_regime.2.1
  refine Fin.cases ?_ ?_ j
  · exact clockExpression_primary_of_isPrimary h0
  · intro i
    refine Fin.cases ?_ ?_ i
    · exact clockExpression_primary_of_isPrimary h1
    · intro i
      exact Fin.elim0 i

end Hilbert16.MixedLayers
