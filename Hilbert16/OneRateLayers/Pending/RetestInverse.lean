import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.Pending.RetestConstant
import Hilbert16.OneRateLayers.Pending.RetestMul
import Hilbert16.OneRateLayers.RetestTransport
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.TaylorGerm
/-!
# Inverses under the retest transport
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m n k m' n' k' : ℕ} {F : FlagSignature m k} {F' : FlagSignature m' k'}
  {b : Space n} {b' : Space n'} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' n' b'}

/- Proof sketch. `1 = flagConstant m (fun _ => 1)` (`ordinaryGermAt` of the constant `1` is `1`, `map_one`), so `retestTransport_constant` gives `T 1 = 1`. With `retestTransport_mul`, `T a * T (Ring.inverse a) = T (a * Ring.inverse a) = T 1 = 1` (`Ring.mul_inverse_cancel`), and symmetrically; hence `T a` is a unit with inverse `T (Ring.inverse a)`, and `Ring.inverse_unit` / `Ring.eq_inverse_of_mul_eq_one`-style lemmas conclude. -/
/-- The retest transport maps the inverse of a unit to the inverse of its transport. -/
theorem retestTransport_ringInverse (R : RetestCoordinates D D') (sign : Bool) (a : FlagArray m n b)
    (ha : IsUnit a) :
    retestTransport R sign (Ring.inverse a) = Ring.inverse (retestTransport R sign a) := by
  have hsourceGerm : ordinaryGermAt b (fun _ => (1 : ℂ)) = 1 := by
    unfold ordinaryGermAt
    rw [dite_eq_left analyticAt_const]
    apply Subtype.ext
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => rfl)
  have htargetGerm : ordinaryGermAt b' (fun _ => (1 : ℂ)) = 1 := by
    unfold ordinaryGermAt
    rw [dite_eq_left analyticAt_const]
    apply Subtype.ext
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => rfl)
  have hsourceOne : flagConstant m (b := b) (fun _ => (1 : ℂ)) = 1 := by
    change CoefficientArray.constantHom m _ (ordinaryGermAt b (fun _ => (1 : ℂ))) = 1
    rw [hsourceGerm, map_one]
  have htargetOne : flagConstant m' (b := b') (fun _ => (1 : ℂ)) = 1 := by
    change CoefficientArray.constantHom m' _ (ordinaryGermAt b' (fun _ => (1 : ℂ))) = 1
    rw [htargetGerm, map_one]
  have hmul : retestTransport R sign a * retestTransport R sign (Ring.inverse a) = 1 := by
    calc
      _ = retestTransport R sign (a * Ring.inverse a) := by rw [retestTransport_mul]
      _ = retestTransport R sign 1 := by rw [Ring.mul_inverse_cancel a ha]
      _ = retestTransport R sign (flagConstant m (b := b) (fun _ => (1 : ℂ))) := by
        rw [hsourceOne]
      _ = flagConstant m' (fun _ => (1 : ℂ)) := retestTransport_constant R sign 1
      _ = 1 := htargetOne
  have hinvMul : retestTransport R sign (Ring.inverse a) * retestTransport R sign a = 1 := by
    calc
      _ = retestTransport R sign (Ring.inverse a * a) := by rw [retestTransport_mul]
      _ = retestTransport R sign 1 := by rw [Ring.inverse_mul_cancel a ha]
      _ = retestTransport R sign (flagConstant m (b := b) (fun _ => (1 : ℂ))) := by
        rw [hsourceOne]
      _ = flagConstant m' (fun _ => (1 : ℂ)) := retestTransport_constant R sign 1
      _ = 1 := htargetOne
  let u : (FlagArray m' n' b')ˣ :=
    ⟨retestTransport R sign a, retestTransport R sign (Ring.inverse a), hmul, hinvMul⟩
  symm
  change Ring.inverse (u : FlagArray m' n' b') = retestTransport R sign (Ring.inverse a)
  rw [Ring.inverse_unit]
  rfl

end Hilbert16.OneRateLayers
