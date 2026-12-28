import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ActionLogTriangular
/-! # Explicit solution of the differentiated action equations -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint

def actionLogSolve (q γ u v : ℝ) (b : Space 3) : Space 3 :=
  ![-b 0 / q, (γ * (-b 0 / q) - b 1) / u, (γ * (-b 0 / q) - b 2) / v]

theorem actionLogSolve_correct (q γ u v : ℝ) (b : Space 3)
    (hq : q ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    actionLogJacobian q γ u v (actionLogSolve q γ u v b) = -b := by
  rw [actionLogJacobian_apply]
  ext j
  fin_cases j <;> simp [actionLogSolve, hq, hu, hv, mul_div_cancel₀] <;> ring

theorem actionLogSolve_unique (q γ u v : ℝ) (b w : Space 3)
    (hq : q ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : b + actionLogJacobian q γ u v w = 0) :
    actionLogSolve q γ u v b = w := by
  apply (actionLogJacobian_bijective q γ u v hq hu hv).1
  rw [actionLogSolve_correct q γ u v b hq hu hv]
  symm
  apply eq_neg_iff_add_eq_zero.mpr
  simpa only [add_comm] using h

end Hilbert16.RawPackets
