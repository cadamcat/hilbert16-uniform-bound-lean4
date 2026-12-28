import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.ExpressionGraphDefs
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Extension
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Families
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.GraphDefs
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Joining
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Polynomials
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Renaming
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Rescaling
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
/-! # Clearing inverse equations with the original nonzero guard -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.TerminalAtomicAssembly
open Set Hilbert16.Blueprint Hilbert16.RawPacketCovers Hilbert16.Graphs

theorem polynomial_graph_inverse {d calls e : ℕ} {P : Fin calls → PrimitiveCall d}
    {U : Set (Space d)} (C : PolynomialGraph P U e)
    (p : AtomPolynomial (fun j => prefixCall e (P j))) (v : Space d → ℝ)
    (hp : C.Represents p v) (hn : ∀ x ∈ U, v x ≠ 0) :
    ∃ extra, ∃ D : PolynomialGraph P U extra, ∃ q, D.Represents q (fun x => (v x)⁻¹) := by
  let V := C.graph.ambient ∩ p.eval ⁻¹' {t : ℝ | t ≠ 0}
  have hV : IsOpen V :=
    (show ContinuousOn p.eval C.graph.ambient from fun z hz =>
      (p.analyticAt_eval (hp.1 z hz)).continuousAt.continuousWithinAt).isOpen_inter_preimage
        C.graph.ambient_open isOpen_ne
  have ht : ∀ x ∈ U, Fin.append x (C.graph.branch x) ∈ V := by
    intro x hx
    refine ⟨(C.graph.tied x (C.base.symm ▸ hx)).1, ?_⟩
    change p.eval _ ≠ 0
    rw [hp.2 x hx]
    exact hn x hx
  let D := C.within V hV ht
  have hd (z : Space (d+e)) (hz : z ∈ D.graph.ambient) : p.eval z ≠ 0 := hz.2.2
  let F := fun z : Space (d+e) => fun _ : Fin 1 => (p.eval z)⁻¹
  have hF : AnalyticOnNhd ℝ F D.graph.ambient := fun z hz =>
    AnalyticAt.pi fun _ => (p.analyticAt_eval (hp.1 z hz.1)).inv (hd z hz)
  let E := terminalAnalyticGraphExtension D.graph F hF
  let old := terminalExtensionOldProjection d e 1
  let m := fun z : Space (d+(e+1)) => Fin.append (fun _ : Fin e => (1 : ℝ))
    (fun _ : Fin 1 => p.eval (old z))
  have hm : AnalyticOnNhd ℝ m E.ambient := by
    intro z hz
    exact terminalAppend_analytic _ _ _ analyticAt_const
      (AnalyticAt.pi fun _ => (p.analyticAt_eval (hp.1 _ hz.1)).comp (old.analyticAt z))
  have hm0 : ∀ z ∈ E.ambient, ∀ i, m z i ≠ 0 := by
    intro z hz i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [m]
    · simpa [m] using hd _ hz
  let G := rescaleGraph E m hm hm0
  let slot : Fin (d+(e+1)) := Fin.natAdd d (Fin.natAdd e 0)
  let eq : Fin (e+1) → AtomPolynomial (fun j => prefixCall (e+1) (P j)) :=
    Fin.addCases (fun i => (C.equation i).rename (leftIndex d e 1))
      (fun _ => (AtomPolynomial.mul (p.rename (leftIndex d e 1))
        (.atom (.coordinate slot))).sub (.constant 1))
  have heq : ∀ z ∈ G.ambient, ∀ i, (eq i).eval z = G.equation z i := by
    intro z hz i
    have hzD : old z ∈ D.graph.ambient := hz
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [eq, Fin.addCases_left, AtomPolynomial.rename_eval _ leftIndex_old, oldProjection_eq]
      change (C.equation j).eval (old z) = _
      rw [C.identity _ hzD.1]
      simp [G, rescaleGraph, E, terminalAnalyticGraphExtension, m, old, D, PolynomialGraph.within]
    · simp only [eq, Fin.addCases_right, AtomPolynomial.eval_sub, AtomPolynomial.eval,
        AtomPolynomial.rename_eval _ leftIndex_old, oldProjection_eq]
      change p.eval (old z) * z slot - 1 = G.equation z (Fin.natAdd e j)
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simp only [G, rescaleGraph, E, terminalAnalyticGraphExtension, Pi.mul_apply,
        Fin.append_right, F, m, terminalExtensionNewProjection,
        ContinuousLinearMap.comp_apply, lastBlockCLM, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.proj_apply]
      change p.eval (old z) * z slot - 1 =
        p.eval (old z) * (z slot - (p.eval (old z))⁻¹)
      rw [mul_sub, mul_inv_cancel₀ (hd _ hzD)]
  let R : PolynomialGraph P U (e+1) := {
    graph := G
    base := C.base
    ambient_base := by
      intro z hz
      have hh := C.ambient_base (old z) hz.1
      rw [← oldProjection_eq] at hh
      change (fun j => z (leftIndex d e 1 (Fin.castAdd e j))) ∈ U at hh
      change (fun j => z (Fin.castAdd (e+1) j)) ∈ U
      simpa only [leftIndex_old] using hh
    equation := eq
    regular := by
      intro z hz i
      have hzD : old z ∈ D.graph.ambient := hz
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [eq, Fin.addCases_left, AtomPolynomial.rename_regular _ leftIndex_old, oldProjection_eq]
        exact C.regular _ hzD.1 j
      · simp only [eq, Fin.addCases_right, AtomPolynomial.sub, AtomPolynomial.RegularAt]
        exact ⟨⟨(AtomPolynomial.rename_regular _ leftIndex_old p z).mpr
          (oldProjection_eq z ▸ hp.1 _ hzD.1), trivial⟩, trivial, trivial⟩
    identity := heq }
  refine ⟨e+1, R, .atom (.coordinate slot), fun _ _ => trivial, ?_⟩
  intro x hx
  change Fin.append x (Fin.append (D.graph.branch x) (F (Fin.append x (D.graph.branch x)))) slot = _
  simp only [slot, Fin.append_right]
  exact congrArg Inv.inv (hp.2 x hx)

end Hilbert16.RawPackets.TerminalAtomicAssembly
