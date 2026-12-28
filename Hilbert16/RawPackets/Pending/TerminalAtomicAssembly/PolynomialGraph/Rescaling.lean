import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.ExpressionGraphDefs
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.GraphDefs
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Polynomials
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
/-! # Nonvanishing rescalings of regular graph equations -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.TerminalAtomicAssembly
open Set Hilbert16.Blueprint Hilbert16.RawPacketCovers Hilbert16.Graphs

def rescaleGraph {d k : ℕ} (G : RegularGraph d k)
    (m : Space (d+k) → Space k) (hm : AnalyticOnNhd ℝ m G.ambient)
    (hn : ∀ z ∈ G.ambient, ∀ i, m z i ≠ 0) : RegularGraph d k :=
  { G with
    equation := fun z => m z * G.equation z
    equation_analytic := fun z hz => (hm z hz).mul (G.equation_analytic z hz)
    tied := fun x hx => ⟨(G.tied x hx).1, by rw [(G.tied x hx).2, mul_zero]⟩
    regular := by
      intro x hx
      let b := Fin.append x (G.branch x)
      have ha : AnalyticAt ℝ (fun y : Space k => Fin.append x y) (G.branch x) :=
        terminalAppend_analytic _ _ _ analyticAt_const analyticAt_id
      have he := ((G.equation_analytic b (G.tied x hx).1).comp ha).differentiableAt.hasFDerivAt
      have hmul := ((hm b (G.tied x hx).1).comp ha).differentiableAt.hasFDerivAt.mul he
      have hd : fderiv ℝ (fun y => m (Fin.append x y) * G.equation (Fin.append x y))
          (G.branch x) = m b • fderiv ℝ (fun y => G.equation (Fin.append x y)) (G.branch x) := by
        convert hmul.fderiv using 1 <;>
          simp [Function.comp_def, b, (G.tied x hx).2]
        congr 1
      rw [hd]
      have hbij : Function.Bijective (fun v : Space k => m b * v) := by
        constructor
        · intro u v huv
          funext i
          exact mul_left_cancel₀ (hn b (G.tied x hx).1 i) (congrFun huv i)
        · intro v
          refine ⟨fun i => v i / m b i, ?_⟩
          funext i
          exact mul_div_cancel₀ _ (hn b (G.tied x hx).1 i)
      exact hbij.comp (G.regular x hx)
    unique := by
      intro x hx y hy he
      apply G.unique x hx y hy
      funext i
      have h := congrFun he i
      change m (Fin.append x y) i * G.equation (Fin.append x y) i = 0 at h
      exact (mul_eq_zero.mp h).resolve_left (hn _ hy i) }

namespace PolynomialGraph
variable {d calls e : ℕ} {P : Fin calls → PrimitiveCall d} {U : Set (Space d)}

def within (C : PolynomialGraph P U e) (V : Set (Space (d+e))) (hV : IsOpen V)
    (ht : ∀ x ∈ U, Fin.append x (C.graph.branch x) ∈ V) : PolynomialGraph P U e where
  graph := { C.graph with
    ambient := C.graph.ambient ∩ V
    ambient_open := C.graph.ambient_open.inter hV
    equation_analytic := C.graph.equation_analytic.mono inter_subset_left
    tied := fun x hx => ⟨⟨(C.graph.tied x hx).1, ht x (C.base ▸ hx)⟩, (C.graph.tied x hx).2⟩
    unique := fun x hx y hy he => C.graph.unique x hx y hy.1 he }
  base := C.base
  ambient_base := fun z hz => C.ambient_base z hz.1
  equation := C.equation
  regular := fun z hz => C.regular z hz.1
  identity := fun z hz => C.identity z hz.1

theorem within_represents (C : PolynomialGraph P U e)
    (V : Set (Space (d+e))) (hV : IsOpen V)
    (ht : ∀ x ∈ U, Fin.append x (C.graph.branch x) ∈ V)
    (p : AtomPolynomial (fun j => prefixCall e (P j))) (v : Space d → ℝ)
    (hp : C.Represents p v) : (C.within V hV ht).Represents p v :=
  ⟨fun z hz => hp.1 z hz.1, hp.2⟩

end PolynomialGraph
end Hilbert16.RawPackets.TerminalAtomicAssembly
