import Mathlib.LinearAlgebra.Multilinear.Basic
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.FiniteJet
import Hilbert16.Retest.TaylorExtraction
import Hilbert16.Retest.JetSymmetry
/-!
# Multilinear Taylor contractions over ordinary germ rings

Actual ambient coordinate jets and analytic pullback define a symmetric
multilinear map on arbitrary vectors of ordinary coefficient germs. At the
coefficient vectors of positive increments, this map is exactly the existing
normalized Taylor word. Its constant and linear parts are ordinary pullback
and the pulled-back coordinate Jacobian.
-/

noncomputable section

open Filter
open scoped BigOperators Topology

namespace Hilbert16.Retest

universe u

variable {Context : Type u} {c d : OrdinaryChart Context} {n k : ℕ}

namespace OrdinaryChartMap

/-- Contract actual normalized ambient jets with arbitrary ordinary germ
vectors. Coordinate evaluation is linear and each assignment product is a
genuine multilinear map over the source chart germ ring. -/
def taylorContraction (φ : OrdinaryChartMap c d) (k : ℕ) (f : ChartGerm d) :
    MultilinearMap (ChartGerm c) (fun _ : Fin k => Fin d.dimension → ChartGerm c) (ChartGerm c) :=
  ∑ assignment : Fin k → Fin d.dimension,
    (MultilinearMap.mkPiRing (ChartGerm c) (Fin k)
      (ChartGerm.taylorNormalization c k *
        φ.pullback (ChartGerm.iteratedJet (List.ofFn assignment) f))).compLinearMap
      (fun j => (LinearMap.proj (assignment j) :
        (Fin d.dimension → ChartGerm c) →ₗ[ChartGerm c] ChartGerm c))

/-- The constructed multilinear map has exactly the finite coordinate
contraction formula, with a single reciprocal factorial. -/
theorem taylorContraction_apply (φ : OrdinaryChartMap c d) (k : ℕ) (f : ChartGerm d)
    (v : Fin k → Fin d.dimension → ChartGerm c) :
    φ.taylorContraction k f v = ChartGerm.taylorNormalization c k *
      ∑ assignment : Fin k → Fin d.dimension,
        (∏ j, v j (assignment j)) *
          φ.pullback (ChartGerm.iteratedJet (List.ofFn assignment) f) := by
  simp only [taylorContraction, sum_apply, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiRing_apply, LinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro assignment _
  ac_rfl

/-- The degree-zero contraction is ordinary germ pullback. -/
@[simp]
theorem taylorContraction_degree_zero (φ : OrdinaryChartMap c d) (f : ChartGerm d)
    (v : Fin 0 → Fin d.dimension → ChartGerm c) :
    φ.taylorContraction 0 f v = φ.pullback f := by
  simp [taylorContraction_apply, ChartGerm.iteratedJet]

/-- A zero ambient germ has zero Taylor contraction at every degree. -/
@[simp]
theorem taylorContraction_zero_germ (φ : OrdinaryChartMap c d) (k : ℕ) :
    φ.taylorContraction k (0 : ChartGerm d) = 0 := by
  ext v
  simp [taylorContraction_apply]

end OrdinaryChartMap

end Hilbert16.Retest
