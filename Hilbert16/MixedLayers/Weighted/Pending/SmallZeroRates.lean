import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.SmallCentralPassage.Defs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallCostGeometry
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/- Proof sketch. A corollary of the proved `mixedSmall_rateData_of_geometry g : MixedSmallRateData S`
(`MixedLayers/SmallCostGeometry.lean`; import it, or its inputs `Pending/SmallRateData`, `Pending/SmallModelLimit`,
`Pending/SmallReferenceRatio`, `Pending/PrimaryLeadingLimit`). Its fields give, in `ℝ`, `0 ≤ intercept`,
`intercept = 0 → 0 < slope` and `fastLower ≤ intercept` on fast indices; cast back to `ℚ` (`Rat.cast_nonneg`,
`Rat.cast_eq_zero`) for the first two clauses, and use `S.fastLower_positive` for `fastLower / 2 ≤ fastLower`. -/
/-- The rates of a small-slope geometry satisfy the zero-slope conditions. Source: `08-mixed.tex:3–65,118–127`. -/
theorem mixedSmall_zeroRates {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) :
    MixedSmallZeroRates S := by
  have R := mixedSmall_rateData_of_geometry g
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    refine ⟨Rat.cast_nonneg.mp (R.left_nonnegative j), ?_⟩
    intro h
    exact (R.left_zero_slope j h).le
  · intro j
    refine ⟨Rat.cast_nonneg.mp (R.right_nonnegative j), ?_⟩
    intro h
    exact (R.right_zero_slope j h).le
  · intro j hj
    exact (half_le_self S.fastLower_positive.le).trans (R.left_fast j hj)
  · intro j hj
    exact (half_le_self S.fastLower_positive.le).trans (R.right_fast j hj)

end Hilbert16.MixedLayers
