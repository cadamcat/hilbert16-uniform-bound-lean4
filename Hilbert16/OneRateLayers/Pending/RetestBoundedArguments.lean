import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
/-!
# Bounded arguments along a retest
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {m n k m' n' k' : ℕ} {F : FlagSignature m k} {F' : FlagSignature m' k'}
  {b : Space n} {b' : Space n'} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' n' b'}

/- Proof sketch. For `x ∈ R.domain`: `R.oldCoordinates x ∈ D.domain` (`R.old_admissible`) and `x ∈ D'.domain` (`R.domain_inside`). Then `A.bounded_identity` at the old point, `R.arguments_identity` and `A'.bounded_identity` at `x` give `A.boundedArguments _ = model.withoutClocks (A.arguments (R.oldCoordinates x)) = model.withoutClocks (A'.arguments x) = A'.boundedArguments _`. -/
/-- A retest keeps the bounded arguments of the kernel: the old bounded arguments at the old ordinary coordinates are the new ones. Source: `07-regular.tex:652–657`. -/
theorem retest_boundedArguments {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {A : PrimitiveFlagMap model D} {A' : PrimitiveFlagMap model D'} (R : PrimitiveRetest A A')
    (x : Space (n' + k')) (hx : x ∈ R.domain) :
    A.boundedArguments (fun l => R.oldCoordinates x (Fin.castAdd k l)) =
      A'.boundedArguments (fun l => x (Fin.castAdd k' l)) := by
  calc
    A.boundedArguments (fun l => R.oldCoordinates x (Fin.castAdd k l)) =
        model.withoutClocks (A.arguments (R.oldCoordinates x)) :=
      (A.bounded_identity (R.oldCoordinates x) (R.old_admissible x hx)).symm
    _ = model.withoutClocks (A'.arguments x) :=
      congrArg model.withoutClocks (R.arguments_identity x hx)
    _ = A'.boundedArguments (fun l => x (Fin.castAdd k' l)) :=
      A'.bounded_identity x (R.domain_inside hx)

end Hilbert16.OneRateLayers
