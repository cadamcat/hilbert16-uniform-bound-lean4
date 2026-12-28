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
/-! # The finite-anchor kernels of an ordinary inner clock -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The index set of the fringe prefactor terms of an ordinary inner clock: prefactors and log choices. -/
def fringeTermIndex (X : AdditiveChargeData K model) (word : List (Fin a)) (sign : Bool) (n' : ℕ) :
    Finset (Σ π : ℤ × ℤ × ℕ × ℕ, Fin π.2.2.2 → Option (Fin m)) :=
  (X.prefactors word sign n').sigma fun _ => Finset.univ

/-- The finite-anchor kernel of an ordinary inner clock in the outer bin `p` (the kernel of the band values
`j ≤ s`, `additivePrefixValue`, `PrefixShifts.lean:2705`). -/
def additivePrefix_boundedFringeKernel (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (vExp : ℕ) (p : ℤ) :
    (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) → ℂ :=
  fun y => boundedFringePrefactorUnit hmodel X G π vExp (y.1, y.2.2) *
    ∑ jQ ∈ Finset.range (binOrderOuter X G word sign n' p),
      X.fringe word sign n' π jQ (binAnchor p) (chartClock0Ord G y.2.2)
        (additiveSmallArgs hmodel X G (y.1, y.2.2)) (chartBoundedOrd G y.2.2) *
        invClockQ hmodel X G (y.1, y.2.2) ^ jQ

end Hilbert16.AdditiveA
