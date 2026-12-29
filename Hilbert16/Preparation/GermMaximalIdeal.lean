import Mathlib.RingTheory.Finiteness.Defs
import Hilbert16.Preparation.GermLocalRing
/-!
# Coordinate generators of the analytic germ maximal ideal

Analytic Hadamard factorization expresses every germ vanishing at the origin
as a sum of coordinate germs multiplied by analytic germs. Hence these finitely
many coordinates generate the maximal ideal.
-/

namespace Hilbert16.Preparation

open Set Filter
open scoped Topology BigOperators

/-- The germ of a coordinate function. -/
def coordinateGerm {n : ℕ} (i : Fin n) : AnalyticGerm n :=
  analyticGermOf (fun x => x i) ((ContinuousLinearMap.proj i : Space n →L[ℝ] ℝ).analyticAt 0)

@[simp]
theorem analyticGermValue_coordinate {n : ℕ} (i : Fin n) :
    analyticGermValue n (coordinateGerm i) = 0 := rfl

end Hilbert16.Preparation
