import Hilbert16.AnalyticOperations.ComplexCoefficientIdentity.RealSlice
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
/-! # A common complex room for ordinary coefficient representatives -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Set Filter Metric
open scoped Topology

/-- Two ordinary holomorphic representatives of the same real coefficient
agree on one complex ball contained in both original domains. The ball is
chosen before any controlled tests or derivative demands.
Source: `04-calculus.tex:636–647`.

Use `analytic_eventuallyEq_of_real_slice` with the two original analytic
representatives at `contains_germ`. Their real eventual equality follows
from `Germ.coe_eq` and the two `coefficient_germ` identities. Intersect
that complex equality neighborhood with both open representative domains,
then choose a positive metric ball in the resulting neighborhood. -/
theorem ordinaryCoefficients_equal_complex_near {n : ℕ} {b : Space n}
    {c d : ComplexOrdinaryGerm b} (P : OrdinaryCoefficient n b c)
    (Q : OrdinaryCoefficient n b d) (hcd : c = d) :
    ∃ r : ℝ, 0 < r ∧
      ball (fun i => (b i : ℂ)) r ⊆ P.domain ∩ Q.domain ∧
      EqOn P.value Q.value (ball (fun i => (b i : ℂ)) r) := by
  have hreal_germ : ((fun t : Space n => P.value (fun j => (t j : ℂ))) : Germ (𝓝 b) ℂ) =
      ((fun t : Space n => Q.value (fun j => (t j : ℂ))) : Germ (𝓝 b) ℂ) := by
    rw [P.coefficient_germ, Q.coefficient_germ, hcd]
  have hreal : (fun t : Space n => P.value (fun j => (t j : ℂ))) =ᶠ[𝓝 b]
      (fun t : Space n => Q.value (fun j => (t j : ℂ))) :=
    Germ.coe_eq.mp hreal_germ
  let pt : ComplexSpace n := fun i => (b i : ℂ)
  have hPa : AnalyticAt ℂ P.value pt := P.analytic pt P.contains_germ
  have hQa : AnalyticAt ℂ Q.value pt := Q.analytic pt Q.contains_germ
  have hEq : P.value =ᶠ[𝓝 pt] Q.value :=
    analytic_eventuallyEq_of_real_slice b hPa hQa hreal
  have hPd : P.domain ∈ 𝓝 pt := P.domain_open.mem_nhds P.contains_germ
  have hQd : Q.domain ∈ 𝓝 pt := Q.domain_open.mem_nhds Q.contains_germ
  have hmem : (P.domain ∩ Q.domain ∩ {z | P.value z = Q.value z}) ∈ 𝓝 pt :=
    Filter.inter_mem (Filter.inter_mem hPd hQd) hEq
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨r, hr, fun z hz => (hsub hz).1, fun z hz => (hsub hz).2⟩

end Hilbert16.AnalyticOperations
