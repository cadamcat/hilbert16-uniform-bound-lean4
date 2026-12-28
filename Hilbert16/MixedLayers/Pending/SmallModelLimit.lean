import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.SmallCostDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:3–65,105–127`.

The mixed clause of A.large_clock_regime gives convergence of the same ratio to S.slopeLimit when undamped. Uniqueness of limits at the nontrivial atTop filter identifies it with zero. Constants: no new property of damped models; only the undamped implication is asserted. -/
theorem mixedSmall_model_limit_zero {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    {C : MixedCertificate K S} (A : PrimitiveFlagMap (.mixed S C) D)
    (hzero : Tendsto (fun q => (PrimitiveCertificate.mixed S C).clock 1 (A.arguments (D.reference q)) /
      (PrimitiveCertificate.mixed S C).clock 0 (A.arguments (D.reference q))) atTop (𝓝 0)) :
    S.damped = false → S.slopeLimit = 0 := by
  intro hd
  exact tendsto_nhds_unique (A.large_clock_regime.2.2.2.2.1 hd) hzero

end Hilbert16.MixedLayers
