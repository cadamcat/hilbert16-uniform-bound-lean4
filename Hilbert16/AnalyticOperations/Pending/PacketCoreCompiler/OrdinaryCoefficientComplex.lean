import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.HolomorphicRealUniqueness
/-! # Complex neighborhood identities for ordinary coefficient representatives -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- Two holomorphic representatives of the SAME real ordinary coefficient
germ agree on a genuine complex neighborhood of the base point. -/
theorem ordinaryCoefficient_complex_eventuallyEq {n : ℕ} {b : Space n}
    {c : ComplexOrdinaryGerm b} (P Q : OrdinaryCoefficient n b c) :
    P.value =ᶠ[𝓝 (fun i => (b i : ℂ))] Q.value := by
  apply holomorphic_eventuallyEq_of_real b P.value Q.value
    (P.analytic _ P.contains_germ) (Q.analytic _ Q.contains_germ)
  exact Germ.coe_eq.mp (P.coefficient_germ.trans Q.coefficient_germ.symm)

/-- A zero real ordinary germ has a holomorphic representative that is
zero on a complex neighborhood, without assuming global vanishing. -/
theorem ordinaryCoefficient_complex_zero_of_germ_zero {n : ℕ} {b : Space n}
    {c : ComplexOrdinaryGerm b} (P : OrdinaryCoefficient n b c) (hc : c = 0) :
    P.value =ᶠ[𝓝 (fun i => (b i : ℂ))] (fun _ => 0) := by
  apply holomorphic_eventuallyEq_of_real b P.value (fun _ => 0)
    (P.analytic _ P.contains_germ) analyticAt_const
  apply Germ.coe_eq.mp
  exact P.coefficient_germ.trans
    (congrArg (fun c : ComplexOrdinaryGerm b => (c : Germ (𝓝 b) ℂ)) hc)

end Hilbert16.AnalyticOperations
