import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
/-! # Terminal coefficients from local comparison on a converging room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Filter Metric
open scoped Topology

variable {n N : ℕ} {b : Space n} {c : Space N}

/-- Analytic functions near the same ordinary limit with locally matching
values on a sequence tending into that limit have the same ordinary germ.
The radii of the local comparisons may depend on the sequence index. -/
theorem analyticAt_germ_eq_of_local {f g : Space N → ℂ}
    (af : AnalyticAt ℝ f c) (ag : AnalyticAt ℝ g c)
    (z : ℕ → Space N) (tends : Tendsto z atTop (𝓝 c))
    (localEq : ∃ᶠ a in atTop, f =ᶠ[𝓝 (z a)] g) : f =ᶠ[𝓝 c] g := by
  obtain ⟨r,hr,room⟩ := Metric.mem_nhds_iff.mp (af.eventually_analyticAt.and ag.eventually_analyticAt)
  have fa : AnalyticOnNhd ℝ f (ball c r) := fun x hx => (room hx).1
  have ga : AnalyticOnNhd ℝ g (ball c r) := fun x hx => (room hx).2
  obtain ⟨a,eq,ha⟩ := (localEq.and_eventually (tends.eventually (ball_mem_nhds c hr))).exists
  have all := fa.eqOn_of_preconnected_of_eventuallyEq ga (convex_ball c r).isPreconnected ha eq
  exact eventuallyEq_of_mem (ball_mem_nhds c hr) all

/-- The actual terminal holomorphic coefficient represents a real
analytic function of its ordinary inputs, with exactly its stored germ. -/
theorem OrdinaryCoefficient.real_analyticAt {v : ComplexOrdinaryGerm b}
    (a : OrdinaryCoefficient n b v) : AnalyticAt ℝ (fun t => a.value (fun j => (t j : ℂ))) b := by
  have coe : AnalyticAt ℝ (fun t : Space n => fun j => (t j : ℂ)) b := by
    apply AnalyticAt.pi
    intro j
    exact (Complex.ofRealCLM.analyticAt _).comp ((ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ).analyticAt b)
  exact ((a.analytic _ a.contains_germ).restrictScalars (𝕜 := ℝ)).comp coe

/-- Compare terminal coefficients under the retained ordinary map. A
local comparison on each sufficiently late matched sample suffices. -/
theorem OrdinaryCoefficient.pullback_of_local
    {v : ComplexOrdinaryGerm b} {w : ComplexOrdinaryGerm c}
    (old : OrdinaryCoefficient n b v) (new : OrdinaryCoefficient N c w)
    (π : Space N →L[ℝ] Space n) (base : π c = b)
    (z : ℕ → Space N) (tends : Tendsto z atTop (𝓝 c))
    (localEq : ∃ᶠ a in atTop,
      (fun t : Space N => new.value (fun j => (t j : ℂ))) =ᶠ[𝓝 (z a)]
        fun t => old.value (fun j => (π t j : ℂ))) :
    w = ComplexOrdinaryGerm.pullback π (π.analyticAt c) base v := by
  have agree := analyticAt_germ_eq_of_local new.real_analyticAt
    (old.real_analyticAt.comp_of_eq (π.analyticAt c) base) z tends localEq
  apply Subtype.ext
  change w.val = v.val.compTendsto π (base ▸ π.continuous.continuousAt)
  rw [← old.coefficient_germ,← new.coefficient_germ,Germ.coe_compTendsto]
  exact Germ.coe_eq.mpr agree

#print axioms analyticAt_germ_eq_of_local
#print axioms OrdinaryCoefficient.pullback_of_local

end Hilbert16.Blueprint
