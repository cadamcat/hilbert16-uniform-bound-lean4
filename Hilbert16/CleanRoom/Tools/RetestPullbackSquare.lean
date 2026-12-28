import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Systems
/-! # Commuting squares of ordinary germ pullbacks -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint.ComplexOrdinaryGerm
open Filter
open scoped Topology

variable {a b c d : ℕ} {x : Space a} {y : Space b} {z : Space c} {u : Space d}

/-- The pullbacks of an analytic coefficient agree around a commuting
square of ordinary maps. -/
theorem pullback_square (f : Space b → Space a) (g : Space d → Space b)
    (h : Space c → Space a) (i : Space d → Space c)
    (af : AnalyticAt ℝ f y) (ag : AnalyticAt ℝ g u)
    (ah : AnalyticAt ℝ h z) (ai : AnalyticAt ℝ i u)
    (bf : f y = x) (bg : g u = y) (bh : h z = x) (bi : i u = z)
    (commute : f ∘ g =ᶠ[𝓝 u] h ∘ i) (v : ComplexOrdinaryGerm x) :
    pullback g ag bg (pullback f af bf v) = pullback i ai bi (pullback h ah bh v) := by
  rw [← ofFun_representative v]
  simp only [pullback_ofFun]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact commute.mono fun t ht => congrArg (representative v) ht

end Hilbert16.Blueprint.ComplexOrdinaryGerm

#print axioms Hilbert16.Blueprint.ComplexOrdinaryGerm.pullback_square
