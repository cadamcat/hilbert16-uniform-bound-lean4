import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.ExpressionGraphDefs
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Extension
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.GraphDefs
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Joining
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Polynomials
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Renaming
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Rescaling
/-! # Finite families of polynomial graph values -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.TerminalAtomicAssembly
open Set Hilbert16.Blueprint Hilbert16.RawPacketCovers Hilbert16.Graphs

variable {d calls : ℕ} {P : Fin calls → PrimitiveCall d} {U : Set (Space d)}

theorem polynomial_graph_family (hU : IsOpen U) :
    ∀ (rows : ℕ) (v : Fin rows → Space d → ℝ),
      (∀ i, ∃ e, ∃ C : PolynomialGraph P U e,
        ∃ p, C.Represents p (v i)) →
      ∃ e, ∃ C : PolynomialGraph P U e,
        ∃ p : Fin rows → AtomPolynomial (fun j => prefixCall e (P j)),
          ∀ i, C.Represents (p i) (v i) := by
  intro rows
  induction rows with
  | zero =>
    intro v hv
    exact ⟨0, PolynomialGraph.empty P U hU, Fin.elim0, fun i => Fin.elim0 i⟩
  | succ rows ih =>
    intro v hv
    obtain ⟨e, C, p, hp⟩ := ih (fun i => v i.succ) (fun i => hv i.succ)
    obtain ⟨f, D, q, hq⟩ := hv 0
    refine ⟨e+f, C.join D,
      Fin.cons (q.rename (rightIndex d e f)) (fun i => (p i).rename (leftIndex d e f)), ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact C.join_right D q (v 0) hq
    · exact C.join_left D (p j) (v j.succ) (hp j)

theorem polynomial_graph_analytic {e a : ℕ} (C : PolynomialGraph P U e)
    (p : Fin a → AtomPolynomial (fun j => prefixCall e (P j)))
    (v : Fin a → Space d → ℝ) (hv : ∀ i, C.Represents (p i) (v i))
    (op : BoundedAnalyticOperation a)
    (hball : ∀ x ∈ U, (fun i => v i x) ∈ Metric.ball op.center op.radius) :
    ∃ extra, ∃ D : PolynomialGraph P U extra,
      ∃ q, D.Represents q (fun x => op.value (fun i => v i x)) := by
  let hp := fun z hz i => (hv i).1 z hz
  let D := C.extend p hp
  let slot := fun i : Fin a => Fin.natAdd d (Fin.natAdd e i)
  let V := {z : Space (d+(e+a)) | (fun i => z (slot i)) ∈ Metric.ball op.center op.radius}
  have hV : IsOpen V := Metric.isOpen_ball.preimage (continuous_pi fun i => continuous_apply (slot i))
  have ht : ∀ x ∈ U, Fin.append x (D.graph.branch x) ∈ V := by
    intro x hx
    have hh : (fun i => Fin.append x (D.graph.branch x) (slot i)) = fun i => v i x := by
      funext i
      exact (C.extend_coordinate p hp v hv i).2 x hx
    change (fun i => Fin.append x (D.graph.branch x) (slot i)) ∈ Metric.ball op.center op.radius
    rw [hh]
    exact hball x hx
  refine ⟨e+a, D.within V hV ht, .atom (.ordinaryAnalytic a op slot), ?_⟩
  constructor
  · intro z hz
    exact ⟨fun _ => trivial, hz.2⟩
  · intro x hx
    change op.value (fun i => Fin.append x (D.graph.branch x) (slot i)) = _
    congr 1
    funext i
    exact (C.extend_coordinate p hp v hv i).2 x hx

end Hilbert16.RawPackets.TerminalAtomicAssembly
