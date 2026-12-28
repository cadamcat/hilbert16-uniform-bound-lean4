import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixWeightedScale
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # Holomorphy of the inner-binned formal kernels -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The inner-binned formal kernel of a primary inner clock is holomorphic where its small arguments lie in
the wide room.

Proof sketch: `additivePrefix_innerFormalKernel` (`Pending/PrefixWeightedScale.lean:1200`) is
`largePrefactorUnit · Σ_{r<B} Σ_{q<binOrderInner p} chargeSeries (formal) (smallArgs) · invClockQ^r ·
invClockInner^q`: as `analyticAt_additiveFormalInner_wide` (`Pending/PrefixBallFormal.lean:101`, private) with the inner range `binOrderInner X word sign n' p` in place of `B` (`analyticAt_largePrefactorUnit`,
`analyticAt_invClockQ`, `analyticAt_invClockInner`, `PrefixShifts.lean`; the charge series by
`analyticOnNhd_formalSeries`, `PrefixShifts.lean:2166`). Source: `06-additive.tex:1400–1434`. -/
theorem analyticOnNhd_additivePrefix_innerFormalKernel_wideRoom (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (r₀ : Fin G.primaryCount) (uExp vExp B : ℕ) (p : ℤ) :
    AnalyticOnNhd ℂ (additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp B p)
      {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G} := by
  intro y hy
  have hy' : (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G := hy
  unfold additivePrefix_innerFormalKernel
  refine (analyticAt_largePrefactorUnit hmodel X G r₀ π uExp vExp hy').mul
    (Finset.analyticAt_fun_sum _ fun r _ => Finset.analyticAt_fun_sum _ fun q _ => ?_)
  exact (((analyticOnNhd_formalSeries hmodel X G word sign n' π r q y hy').mul
    ((analyticAt_invClockQ hmodel X G hy').pow r)).mul
    ((analyticAt_invClockInner hmodel X G hy').pow q))

end Hilbert16.AdditiveA
