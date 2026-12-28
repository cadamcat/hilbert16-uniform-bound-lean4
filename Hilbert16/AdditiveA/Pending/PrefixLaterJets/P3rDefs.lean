import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixWeightedScale
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # The truncated formal kernels at the inner replacement of the infinite-anchor kernels -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The inner-binned formal kernel of a primary inner clock with the two profile degrees `κ0, κ1` of the
charge arguments truncated at the outer order `B`: the optimal `h_q` series (bin `p`) of the infinite-anchor
kernel `additiveInfiniteInner … B`, written in the inverse inner clock of the slots. At the inner replacement
of the band `l` it is compared with the infinite-anchor kernel (`X.infinite_formal`), and from the band `l + 1`
on it has the extractions of `additivePrefix_innerFormalKernel`.
Source: `06-additive.tex:1385–1420`. -/
def additiveInfiniteFormalKernel (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (r₀ : Fin G.primaryCount) (uExp vExp B : ℕ) (p : ℤ) :
    (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) → ℂ :=
  fun y => largePrefactorUnit hmodel X G r₀ π uExp vExp (y.1, y.2.2) *
    ∑ jQ ∈ Finset.range B, ∑ jq ∈ Finset.range (binOrderInner X word sign n' p),
      ∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B,
        chargeSeries
            (fun κ' : Fin 3 → ℕ =>
              X.formal word sign n' π jQ jq ![κ0, κ1, κ' 0, κ' 1, κ' 2] (chartBoundedOrd G y.2.2))
            (chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2))) *
          (additiveSmallArgs hmodel X G (y.1, y.2.2) 0) ^ κ0 *
          (additiveSmallArgs hmodel X G (y.1, y.2.2) 1) ^ κ1 *
          invClockQ hmodel X G (y.1, y.2.2) ^ jQ * invClockInner X G (y.1, y.2.2) ^ jq

end Hilbert16.AdditiveA
