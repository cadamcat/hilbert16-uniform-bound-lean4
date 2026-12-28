import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
/-!
# Retests keep the value of a bounded clock
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m n k m' n' k' : ℕ} {F : FlagSignature m k} {F' : FlagSignature m' k'}
  {b : Space n} {b' : Space n'} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' n' b'}

/- Proof sketch. For `x ∈ R.domain`: `R.oldCoordinates x ∈ D.domain` (`R.old_admissible`)
and `x ∈ D'.domain` (`R.domain_inside`). Then `A.clock_identity` at
`R.oldCoordinates x`, `R.arguments_identity x hx` and `A'.clock_identity` at `x`, with
`hv`, `hv'` and `ClockExpression.eval` of `.ordinary`, give the identity. -/
/-- Along a retest a bounded clock keeps its value. -/
theorem retest_ordinary_clock {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {A : PrimitiveFlagMap model D} {A' : PrimitiveFlagMap model D'} (R : PrimitiveRetest A A')
    (j : Fin 2) {v : BoundedOrdinaryInput D.ordinaryDomain}
    {v' : BoundedOrdinaryInput D'.ordinaryDomain}
    (hv : A.clockExpression j = .ordinary v) (hv' : A'.clockExpression j = .ordinary v') :
    ∀ x ∈ R.domain, v.value (fun l => R.oldCoordinates x (Fin.castAdd k l)) =
      v'.value (fun l => x (Fin.castAdd k' l)) := by
  intro x hx
  have hOld : model.clock j (A.arguments (R.oldCoordinates x)) =
      v.value (fun l => R.oldCoordinates x (Fin.castAdd k l)) := by
    simpa [hv, ClockExpression.eval] using
      A.clock_identity (R.oldCoordinates x) (R.old_admissible x hx) j
  have hNew : model.clock j (A'.arguments x) =
      v'.value (fun l => x (Fin.castAdd k' l)) := by
    simpa [hv', ClockExpression.eval] using
      A'.clock_identity x (R.domain_inside hx) j
  calc
    v.value (fun l => R.oldCoordinates x (Fin.castAdd k l)) =
        model.clock j (A.arguments (R.oldCoordinates x)) := hOld.symm
    _ = model.clock j (A'.arguments x) := congrArg (model.clock j) (R.arguments_identity x hx)
    _ = v'.value (fun l => x (Fin.castAdd k' l)) := hNew

end Hilbert16.AdditiveA
