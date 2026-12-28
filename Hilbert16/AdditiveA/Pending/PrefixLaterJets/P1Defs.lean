import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.LaterValues
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # The finite-anchor kernels of a primary inner clock -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The finite-anchor kernel of a primary inner clock in the outer bin `p` (the kernel of the band values
`j ≤ min l r`, `additivePrefixValue`, `PrefixShifts.lean:2705`; the inner clock is read in the parameter slot). -/
def additivePrefix_largeFringeKernel (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (r₀ : Fin G.primaryCount)
    (uExp vExp : ℕ) (p : ℤ) :
    (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) → ℂ :=
  fun y => largePrefactorUnit hmodel X G r₀ π uExp vExp (y.1, y.2.2) *
    ∑ jQ ∈ Finset.range (binOrderOuter X G word sign n' p),
      X.fringe word sign n' π jQ (binAnchor p) y.2.1
        (additiveSmallArgs hmodel X G (y.1, y.2.2)) (chartBoundedOrd G y.2.2) *
        invClockQ hmodel X G (y.1, y.2.2) ^ jQ

end Hilbert16.AdditiveA
