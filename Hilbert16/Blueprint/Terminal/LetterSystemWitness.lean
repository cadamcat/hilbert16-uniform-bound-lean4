import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Terminal.Presentations
/-! # An affine endpoint-difference expression system -/

noncomputable section

namespace Hilbert16.Blueprint

open Set
open Hilbert16.Graphs

/-- The zero-argument ordinary box is bounded and has an entire extension. -/
def zeroDisplacementExtension : OrdinaryKernelExtension zeroDisplacementKernel where
  bounded := by
    have h : (univ : Set (Space 0)) = Metric.ball 0 1 := by
      ext x
      have hx : x = (0 : Space 0) := Subsingleton.elim _ _
      simp [hx]
    change Bornology.IsBounded (univ : Set (Space 0))
    rw [h]
    exact Metric.isBounded_ball
  domain := univ
  domain_open := isOpen_univ
  closure_inside := by intro x hx; exact Set.mem_univ _
  extension := fun _ => 0
  analytic := analyticOnNhd_const
  identity := by intro x hx; rfl

end Hilbert16.Blueprint
