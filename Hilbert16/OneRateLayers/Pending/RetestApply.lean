import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TaylorRetest
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.RetestTransport
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ArrayTransport
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.CoefficientTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# The retest extraction of a paired array is its lateral transport
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m n k m' n' k' : ℕ} {F : FlagSignature m k} {F' : FlagSignature m' k'}
  {b : Space n} {b' : Space n'} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' n' b'}

/- Proof sketch. `TaylorRetest.apply sign` reads only `source sign`, the increments at `sign` and `rawSupport sign`, and these fields of `retestTaylor R source` and `retestTaylor R (fun _ => source sign)` agree (unfold `retestTaylor`, `TaylorRetest.apply`, `pairedArrayInChart`). For the positive branch of `arrayOfCoeff`: every Taylor contribution of `Retest.extractTaylorCoefficient` sits at a raw exponent plus a finite sum of increment exponents, so the support of the transported coefficients lies in `rawSupport sign + AddSubmonoid.closure (incrementSupport sign)`, prefix left finite by `Retest.PrefixLeftFinite.add`, `Retest.PrefixLeftFinite.addSubmonoid_closure` (increments are positive) and `PrefixLeftFinite.mono`. -/
/-- The extraction of a paired array along a retest is, on each lateral side, the transport of that side's array. -/
theorem retestTaylor_apply_germ (R : RetestCoordinates D D') (source : PairedArray m n b)
    (sign : Bool) (ν : FlagExponent m') :
    ((retestTaylor R source).apply sign ν).germ = (retestTransport R sign (source sign)).coeff ν := by
  classical
  let T := retestTaylor R (fun _ => source sign)
  have h_supp : Function.support (fun μ => (T.apply sign μ).germ) ⊆ Function.support (T.apply sign) := by
    intro μ hμ
    simp only [Function.mem_support] at hμ ⊢
    intro h0
    apply hμ
    rw [h0]
    exact map_zero (ComplexChartGerm.ringEquiv _)
  have h_finite : PrefixLeftFinite (Function.support fun μ => (T.apply sign μ).germ) :=
    (Retest.prefixLeftFinite_coefficientTransport
      (T.raw_left_finite sign) (T.increment_left_finite sign) (T.increment_positive sign) _ _).mono h_supp
  unfold retestTransport
  rw [arrayOfCoeff, dif_pos h_finite]
  rfl

end Hilbert16.OneRateLayers
