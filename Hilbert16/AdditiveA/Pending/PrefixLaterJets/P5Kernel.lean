import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # Holomorphy of the double formal kernels -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Pointwise holomorphy of the double formal kernel at a point of the wide room: the large
prefactor is holomorphic there, and each term of the double sum is a product of the formal series
with the powers of the two inverse clocks, which are holomorphic there too. -/
private theorem analyticAt_additiveFormalInner_wideRoom_pt (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r0 : Fin G.primaryCount) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp B : ℕ)
    {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)}
    (hy : (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G) :
    AnalyticAt ℂ (additiveFormalInner hmodel X G r0 word sign n' π uExp vExp B) y := by
  unfold additiveFormalInner
  refine (analyticAt_largePrefactorUnit hmodel X G r0 π uExp vExp hy).mul ?_
  refine Finset.analyticAt_fun_sum _ fun jQ _ => Finset.analyticAt_fun_sum _ fun jq _ => ?_
  exact (((analyticOnNhd_formalSeries hmodel X G word sign n' π jQ jq y hy).mul
    ((analyticAt_invClockQ hmodel X G hy).pow jQ)).mul
    ((analyticAt_invClockInner hmodel X G hy).pow jq))

/-- The double formal kernel of a primary inner clock is holomorphic where its small arguments lie in
the wide room.

Proof sketch: as in `analyticAt_additiveFormalInner_wide` (`Pending/PrefixBallFormal.lean:101`)
and conclude pointwise. Source: `06-additive.tex:1350–1384`. -/
theorem analyticOnNhd_additiveFormalInner_wideRoom (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r0 : Fin G.primaryCount) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp B : ℕ) :
    AnalyticOnNhd ℂ (additiveFormalInner hmodel X G r0 word sign n' π uExp vExp B)
      {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G} := by
  intro y hy
  exact analyticAt_additiveFormalInner_wideRoom_pt hmodel X G r0 word sign n' π uExp vExp B hy

end Hilbert16.AdditiveA
