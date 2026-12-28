import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.ExpressionGraphDefs
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Families
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.GraphDefs
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Inverses
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Joining
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Polynomials
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Renaming
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Roots
/-! # Structural polynomial compilation of finite terminal syntax -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.TerminalAtomicAssembly
open Set Hilbert16.Blueprint Hilbert16.RawPacketCovers Hilbert16.Graphs

theorem polynomial_graph_expression {d calls : ℕ} (P : Fin calls → PrimitiveCall d)
    (U : Set (Space d)) (hU : IsOpen U) (e : TerminalExpression P) :
    (∀ x ∈ U, e.RegularAt x) →
    ∃ extra, ∃ C : PolynomialGraph P U extra, ∃ p, C.Represents p e.eval := by
  let B := PolynomialGraph.empty P U hU
  have hflat (x : Space d) : Fin.append x (B.graph.branch x) = x := by
    funext i
    exact Fin.append_left x (B.graph.branch x) i
  induction e with
  | constant c =>
    intro _
    exact ⟨0, B, .constant c, (fun _ _ => trivial), fun _ _ => rfl⟩
  | coordinate j =>
    intro _
    refine ⟨0, B, .atom (.coordinate j), (fun _ _ => trivial), ?_⟩
    intro x hx
    rw [hflat]
    rfl
  | primitive j word =>
    intro hreg
    refine ⟨0, B, .atom (.primitive j word), ?_, ?_⟩
    · intro z hz
      exact hreg (firstBlockCLM d 0 z) (B.ambient_base z hz)
    · intro x hx
      rw [hflat]
      rfl
  | affineExponential c a =>
    intro _
    refine ⟨0, B, .atom (.affineExponential c a), (fun _ _ => trivial), ?_⟩
    intro x hx
    rw [hflat]
    rfl
  | rationalPower j q =>
    intro hreg
    exact polynomial_graph_rationalPower P U hU j q hreg
  | add f g ihf ihg =>
    intro hreg
    obtain ⟨a,C,p,hp⟩ := ihf (fun x hx => (hreg x hx).1)
    obtain ⟨b,D,q,hq⟩ := ihg (fun x hx => (hreg x hx).2)
    have hl := C.join_left D p f.eval hp
    have hr := C.join_right D q g.eval hq
    refine ⟨a+b, C.join D, .add (p.rename (leftIndex d a b)) (q.rename (rightIndex d a b)), ?_, ?_⟩
    · intro z hz
      exact ⟨hl.1 z hz,hr.1 z hz⟩
    · intro x hx
      exact congrArg₂ (· + ·) (hl.2 x hx) (hr.2 x hx)
  | mul f g ihf ihg =>
    intro hreg
    obtain ⟨a,C,p,hp⟩ := ihf (fun x hx => (hreg x hx).1)
    obtain ⟨b,D,q,hq⟩ := ihg (fun x hx => (hreg x hx).2)
    have hl := C.join_left D p f.eval hp
    have hr := C.join_right D q g.eval hq
    refine ⟨a+b, C.join D, .mul (p.rename (leftIndex d a b)) (q.rename (rightIndex d a b)), ?_, ?_⟩
    · intro z hz
      exact ⟨hl.1 z hz,hr.1 z hz⟩
    · intro x hx
      exact congrArg₂ (· * ·) (hl.2 x hx) (hr.2 x hx)
  | inv f ih =>
    intro hreg
    obtain ⟨a,C,p,hp⟩ := ih (fun x hx => (hreg x hx).1)
    exact polynomial_graph_inverse C p f.eval hp (fun x hx => (hreg x hx).2)
  | analytic a op args ih =>
    intro hreg
    obtain ⟨extra,C,p,hp⟩ := polynomial_graph_family hU a (fun i => (args i).eval)
      (fun i => ih i (fun x hx => (hreg x hx).1 i))
    exact polynomial_graph_analytic C p (fun i => (args i).eval) hp op
      (fun x hx => (hreg x hx).2)

end Hilbert16.RawPackets.TerminalAtomicAssembly
