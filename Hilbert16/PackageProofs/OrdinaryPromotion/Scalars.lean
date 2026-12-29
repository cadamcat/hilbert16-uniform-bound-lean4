import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.PackageProofs.InsertLogarithm.ConvertedSignature
import Hilbert16.PackageProofs.InsertLogarithm.CoordinatePullback
import Hilbert16.PackageProofs.InsertLogarithm.InsertedSignature
import Hilbert16.PackageProofs.LinearReduction.Coordinates
/-!
# The logarithm of a vanishing signed coordinate

The positive logarithmic escape has an exact signed exponential inverse.
Every divergent affine expansion has a positive first large coefficient.
-/

noncomputable section

namespace Hilbert16.PackageProofs.OrdinaryPromotion

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- The signed exponential of an affine scale expression is analytic on the
entire ordinary and scale coordinate space. -/
def promotionRecovery {n m : ℕ} (sign : Bool) (c : Space m)
    (residual : Space n →L[ℝ] ℝ) (constant : ℝ) (x : Space (n + m)) : ℝ :=
  lateralSign sign * Real.exp (-(∑ i, c i * x (Fin.natAdd n i)) -
    (residual (fun i => x (Fin.castAdd m i)) + constant))

@[simp] theorem promotionRecovery_append {n m : ℕ} (sign : Bool) (c : Space m)
    (residual : Space n →L[ℝ] ℝ) (constant : ℝ) (t : Space n) (z : Space m) :
    promotionRecovery sign c residual constant (Fin.append t z) =
      lateralSign sign * Real.exp (-(∑ i, c i * z i) - (residual t + constant)) := by
  simp only [promotionRecovery, Fin.append_right, Fin.append_left]

end Hilbert16.PackageProofs.OrdinaryPromotion
