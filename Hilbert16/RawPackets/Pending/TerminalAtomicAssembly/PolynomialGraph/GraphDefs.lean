import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.Pending.JointRegularGraphPair
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.ExpressionGraphDefs
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Polynomials
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Renaming
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
/-! # Polynomial presentations of regular graphs -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.TerminalAtomicAssembly
open Set Hilbert16.Blueprint Hilbert16.RawPacketCovers Hilbert16.Graphs

structure PolynomialGraph {d calls : ℕ} (P : Fin calls → PrimitiveCall d)
    (U : Set (Space d)) (extra : ℕ) where
  graph : RegularGraph d extra
  base : graph.base = U
  ambient_base : ∀ z ∈ graph.ambient, firstBlockCLM d extra z ∈ U
  equation : Fin extra → AtomPolynomial (fun j => prefixCall extra (P j))
  regular : ∀ z ∈ graph.ambient, ∀ i, (equation i).RegularAt z
  identity : ∀ z ∈ graph.ambient, ∀ i, (equation i).eval z = graph.equation z i

namespace PolynomialGraph
variable {d calls extra : ℕ} {P : Fin calls → PrimitiveCall d} {U : Set (Space d)}

def Represents (C : PolynomialGraph P U extra)
    (p : AtomPolynomial (fun j => prefixCall extra (P j))) (v : Space d → ℝ) : Prop :=
  (∀ z ∈ C.graph.ambient, p.RegularAt z) ∧
    ∀ x ∈ U, p.eval (Fin.append x (C.graph.branch x)) = v x

def empty (P : Fin calls → PrimitiveCall d) (U : Set (Space d)) (hU : IsOpen U) :
    PolynomialGraph P U 0 where
  graph := {
    base := U
    base_open := hU
    branch := fun _ => 0
    branch_analytic := fun _ _ => analyticAt_const
    equation := fun _ => 0
    ambient := firstBlockCLM d 0 ⁻¹' U
    ambient_open := hU.preimage (firstBlockCLM d 0).continuous
    equation_analytic := fun _ _ => analyticAt_const
    tied := by
      intro x hx
      refine ⟨?_, rfl⟩
      change firstBlockCLM d 0 (Fin.append x 0) ∈ U
      rwa [terminal_firstBlock_append]
    regular := fun _ _ => ⟨fun _ _ _ => Subsingleton.elim _ _,
      fun y => ⟨0, Subsingleton.elim _ _⟩⟩
    unique := fun _ _ _ _ _ => Subsingleton.elim _ _ }
  base := rfl
  ambient_base := fun _ hz => hz
  equation := Fin.elim0
  regular := fun _ _ i => Fin.elim0 i
  identity := fun _ _ i => Fin.elim0 i

def finish {rows : ℕ} (C : PolynomialGraph P U extra)
    (expression : Fin rows → TerminalExpression P)
    (v : Fin rows → AtomPolynomial (fun j => prefixCall extra (P j)))
    (hv : ∀ i, C.Represents (v i) (expression i).eval) :
    ExpressionGraph P expression U extra := by
  classical
  let S := (Finset.univ.biUnion fun i => (C.equation i).support) ∪
    (Finset.univ.biUnion fun i => (v i).support)
  let index := Fintype.equivFin {a // a ∈ S}
  have he (i : Fin extra) : (C.equation i).support ⊆ S := by
    intro a ha
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ha⟩)
  have hval (i : Fin rows) : (v i).support ⊆ S := by
    intro a ha
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ha⟩)
  refine {
    graph := C.graph
    base_subset := by rw [C.base]
    ambient_base := C.ambient_base
    atomCount := Fintype.card {a // a ∈ S}
    atom := fun i => (index.symm i).val
    atom_regular := ?_
    value := fun i => (v i).toReal S index (hval i)
    value_identity := ?_
    equation := fun i => (C.equation i).toReal S index (he i)
    equation_identity := ?_ }
  · intro z hz i
    have hmem := (index.symm i).property
    rcases Finset.mem_union.mp hmem with hmem | hmem
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hmem
      exact (C.equation j).regular_support (C.regular z hz j) _ hj
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hmem
      exact (v j).regular_support ((hv j).1 z hz) _ hj
  · intro x hx i
    rw [AtomPolynomial.toReal_eval]
    exact (hv i).2 x (C.base ▸ hx)
  · intro z hz i
    rw [AtomPolynomial.toReal_eval]
    exact C.identity z hz i

end PolynomialGraph
end Hilbert16.RawPackets.TerminalAtomicAssembly
