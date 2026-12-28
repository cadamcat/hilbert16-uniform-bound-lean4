import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.HolomorphicRealUniqueness
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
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

/-- Both original coefficient domains and their exact value identity
hold on one open complex neighborhood of the SAME ordinary base point. -/
theorem ordinaryCoefficient_complex_common_room {n : ℕ} {b : Space n}
    {c : ComplexOrdinaryGerm b} (P Q : OrdinaryCoefficient n b c) :
    ∃ U : Set (ComplexSpace n), IsOpen U ∧ (fun i => (b i : ℂ)) ∈ U ∧
      U ⊆ P.domain ∩ Q.domain ∧ EqOn P.value Q.value U := by
  have hP : ∀ᶠ x in 𝓝 (fun i => (b i : ℂ)), x ∈ P.domain :=
    P.domain_open.mem_nhds P.contains_germ
  have hQ : ∀ᶠ x in 𝓝 (fun i => (b i : ℂ)), x ∈ Q.domain :=
    Q.domain_open.mem_nhds Q.contains_germ
  have hn := hP.and (hQ.and (ordinaryCoefficient_complex_eventuallyEq P Q))
  obtain ⟨U, hU, hopen, hb⟩ := _root_.mem_nhds_iff.mp hn
  exact ⟨U, hopen, hb, fun x hx => ⟨(hU hx).1, (hU hx).2.1⟩,
    fun x hx => (hU hx).2.2⟩

end Hilbert16.AnalyticOperations
