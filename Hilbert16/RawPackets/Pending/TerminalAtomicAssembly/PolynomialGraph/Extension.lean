import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.ExpressionGraphDefs
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.GraphDefs
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Joining
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Polynomials
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Renaming
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
/-! # Copying polynomial values into independent argument coordinates -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.TerminalAtomicAssembly
open Set Hilbert16.Blueprint Hilbert16.RawPacketCovers Hilbert16.Graphs

variable {d calls e r : ℕ} {P : Fin calls → PrimitiveCall d} {U : Set (Space d)}

theorem oldProjection_eq (z : Space (d+(e+r))) :
    (fun i => z (leftIndex d e r i)) = terminalExtensionOldProjection d e r z := by
  rw [← terminal_append_blocks z, ← terminal_append_blocks (lastBlockCLM d (e+r) z)]
  rw [leftIndex_append, terminalExtensionOldProjection_append]

namespace PolynomialGraph

def extend (C : PolynomialGraph P U e)
    (p : Fin r → AtomPolynomial (fun j => prefixCall e (P j)))
    (hp : ∀ z ∈ C.graph.ambient, ∀ i, (p i).RegularAt z) : PolynomialGraph P U (e+r) where
  graph := terminalAnalyticGraphExtension C.graph (fun z i => (p i).eval z)
    (fun z hz => AnalyticAt.pi fun i => (p i).analyticAt_eval (hp z hz i))
  base := C.base
  ambient_base := by
    intro z hz
    have h := C.ambient_base (terminalExtensionOldProjection d e r z) hz
    rw [← oldProjection_eq] at h
    change (fun j => z (leftIndex d e r (Fin.castAdd e j))) ∈ U at h
    change (fun j => z (Fin.castAdd (e+r) j)) ∈ U
    simpa only [leftIndex_old] using h
  equation := Fin.addCases
    (fun i => (C.equation i).rename (leftIndex d e r))
    (fun i => (AtomPolynomial.atom (.coordinate (Fin.natAdd d (Fin.natAdd e i)))).sub
      ((p i).rename (leftIndex d e r)))
  regular := by
    intro z hz i
    change terminalExtensionOldProjection d e r z ∈ C.graph.ambient at hz
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.addCases_left, AtomPolynomial.rename_regular _ leftIndex_old, oldProjection_eq]
      exact C.regular _ hz j
    · simp only [Fin.addCases_right, AtomPolynomial.sub, AtomPolynomial.RegularAt]
      exact ⟨trivial, trivial, (AtomPolynomial.rename_regular _ leftIndex_old _ z).mpr
        (oldProjection_eq z ▸ hp _ hz j)⟩
  identity := by
    intro z hz i
    change terminalExtensionOldProjection d e r z ∈ C.graph.ambient at hz
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.addCases_left, AtomPolynomial.rename_eval _ leftIndex_old, oldProjection_eq]
      simp only [terminalAnalyticGraphExtension, Fin.append_left]
      exact C.identity _ hz j
    · simp only [Fin.addCases_right, AtomPolynomial.eval_sub,
        AtomPolynomial.rename_eval _ leftIndex_old, oldProjection_eq]
      simp only [terminalAnalyticGraphExtension, Fin.append_right, Pi.sub_apply,
        terminalExtensionNewProjection, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.proj_apply, AtomPolynomial.eval, TerminalAtom.eval,
        TerminalAtom.expression, TerminalExpression.eval, ContinuousLinearMap.comp_apply,
        lastBlockCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]

theorem extend_branch (C : PolynomialGraph P U e)
    (p : Fin r → AtomPolynomial (fun j => prefixCall e (P j)))
    (hp : ∀ z ∈ C.graph.ambient, ∀ i, (p i).RegularAt z) (x : Space d) :
    (C.extend p hp).graph.branch x =
      Fin.append (C.graph.branch x) (fun i => (p i).eval (Fin.append x (C.graph.branch x))) := rfl

theorem extend_represents (C : PolynomialGraph P U e)
    (p : Fin r → AtomPolynomial (fun j => prefixCall e (P j)))
    (hp : ∀ z ∈ C.graph.ambient, ∀ i, (p i).RegularAt z)
    (q : AtomPolynomial (fun j => prefixCall e (P j))) (v : Space d → ℝ)
    (hq : C.Represents q v) :
    (C.extend p hp).Represents (q.rename (leftIndex d e r)) v := by
  constructor
  · intro z hz
    rw [AtomPolynomial.rename_regular _ leftIndex_old, oldProjection_eq]
    exact hq.1 _ hz
  · intro x hx
    rw [AtomPolynomial.rename_eval _ leftIndex_old, extend_branch, leftIndex_append]
    exact hq.2 x hx

theorem extend_coordinate (C : PolynomialGraph P U e)
    (p : Fin r → AtomPolynomial (fun j => prefixCall e (P j)))
    (hp : ∀ z ∈ C.graph.ambient, ∀ i, (p i).RegularAt z)
    (v : Fin r → Space d → ℝ) (hv : ∀ i, C.Represents (p i) (v i)) (i : Fin r) :
    (C.extend p hp).Represents (.atom (.coordinate (Fin.natAdd d (Fin.natAdd e i)))) (v i) := by
  refine ⟨fun _ _ => trivial, ?_⟩
  intro x hx
  change Fin.append x ((C.extend p hp).graph.branch x) (Fin.natAdd d (Fin.natAdd e i)) = _
  rw [extend_branch]
  simpa using (hv i).2 x hx

end PolynomialGraph
end Hilbert16.RawPackets.TerminalAtomicAssembly
