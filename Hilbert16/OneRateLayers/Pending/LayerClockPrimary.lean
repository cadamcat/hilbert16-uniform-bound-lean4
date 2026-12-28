import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
/-!
# The layer clock is primary
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. `A.large_clock_regime` in the `.layer` case is `(A.clockExpression 0).IsPrimary ∧ _` (it reduces by `simp only` / `exact A.large_clock_regime.1` after `change`); then case on `A.clockExpression 0`: the `.ordinary` case contradicts `IsPrimary` (`ClockExpression.IsPrimary` is `False`), the `.primary r` case gives `⟨r, rfl⟩`. -/
/-- The clock of a layer flag substitution is a retained primary combination. Source: `07-regular.tex:16–22`. -/
theorem layer_clock_primary {a : ℕ} {K : ScalarKernel a} {S : LayerSpec} {C : LayerCertificate K S}
    {D : RealFlagCoordinates F n b} (A : PrimitiveFlagMap (.layer S C) D) :
    ∃ r, A.clockExpression 0 = .primary r := by
  have hprimary : (A.clockExpression 0).IsPrimary := A.large_clock_regime.1
  cases hclock : A.clockExpression 0 with
  | primary r => exact ⟨r, rfl⟩
  | ordinary value =>
      simp only [hclock, ClockExpression.IsPrimary] at hprimary

end Hilbert16.OneRateLayers
