import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# The geometric exponent monoid is prefix left finite
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/- Proof sketch. Source: `06-additive.tex:1420–1430`. The generators `exponentOfCoordinates m (additiveGeomExponent hmodel X G t)`
are finitely many (`t : Fin (5 + 6 * m)`) and lexicographically positive (`additiveGeomExponent_positive`). The additive
closure of a finite set of positive exponents is prefix left finite: the argument of `layerExponentMonoid_prefixLeftFinite`
(`OneRateLayers/LayerRawJet.lean:43–63`) or `PrefixLeftFinite.addSubmonoid_closure` if available. -/
/-- The geometric exponent monoid is prefix left finite. -/
theorem additiveGeomShifts_prefixLeftFinite (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) :
    Retest.PrefixLeftFinite (additiveGeomShifts hmodel X G) := by
  unfold additiveGeomShifts
  exact (Retest.PrefixLeftFinite.of_finite (Set.finite_range _)).addSubmonoid_closure (by
    rintro _ ⟨t, rfl⟩
    exact additiveGeomExponent_positive hmodel X G t)

end Hilbert16.AdditiveA
