import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.JointRegularGraphPair
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.ExpressionGraphDefs
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.GraphDefs
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Polynomials
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.PolynomialGraph.Renaming
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
/-! # Joining polynomial graphs without losing their independent atoms -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.TerminalAtomicAssembly
open Set Hilbert16.Blueprint Hilbert16.RawPacketCovers Hilbert16.Graphs

variable {d calls e f : ℕ} {P : Fin calls → PrimitiveCall d} {U : Set (Space d)}

def leftIndex (d e f : ℕ) : Fin (d + e) → Fin (d + (e + f)) :=
  Fin.addCases (Fin.castAdd (e + f)) (fun j => Fin.natAdd d (Fin.castAdd f j))

def rightIndex (d e f : ℕ) : Fin (d + f) → Fin (d + (e + f)) :=
  Fin.addCases (Fin.castAdd (e + f)) (fun j => Fin.natAdd d (Fin.natAdd e j))

@[simp] theorem leftIndex_old (j : Fin d) :
    leftIndex d e f (Fin.castAdd e j) = Fin.castAdd (e + f) j := by simp [leftIndex]
@[simp] theorem rightIndex_old (j : Fin d) :
    rightIndex d e f (Fin.castAdd f j) = Fin.castAdd (e + f) j := by simp [rightIndex]

@[simp] theorem leftIndex_append (x : Space d) (y : Space e) (z : Space f) :
    (fun i => Fin.append x (Fin.append y z) (leftIndex d e f i)) = Fin.append x y := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [leftIndex]
@[simp] theorem rightIndex_append (x : Space d) (y : Space e) (z : Space f) :
    (fun i => Fin.append x (Fin.append y z) (rightIndex d e f i)) = Fin.append x z := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [rightIndex]

namespace PolynomialGraph

def joinData (C : PolynomialGraph P U e) (D : PolynomialGraph P U f) :
    JoinedRegularGraphs C.graph D.graph :=
  Classical.choice (joint_regular_graph_pair_exists C.graph D.graph)

theorem join_ambient (C : PolynomialGraph P U e) (D : PolynomialGraph P U f)
    (z : Space (d + (e + f))) :
    z ∈ (joinData C D).graph.ambient ↔
      (fun i => z (leftIndex d e f i)) ∈ C.graph.ambient ∧
      (fun i => z (rightIndex d e f i)) ∈ D.graph.ambient := by
  rw [← terminal_append_blocks z, ← terminal_append_blocks (lastBlockCLM d (e+f) z)]
  rw [(joinData C D).ambient, leftIndex_append, rightIndex_append]

theorem join_equation (C : PolynomialGraph P U e) (D : PolynomialGraph P U f)
    (z : Space (d + (e + f))) :
    (joinData C D).graph.equation z =
      Fin.append (C.graph.equation (fun i => z (leftIndex d e f i)))
        (D.graph.equation (fun i => z (rightIndex d e f i))) := by
  rw [← terminal_append_blocks z, ← terminal_append_blocks (lastBlockCLM d (e+f) z)]
  rw [(joinData C D).equation, leftIndex_append, rightIndex_append]

def join (C : PolynomialGraph P U e) (D : PolynomialGraph P U f) :
    PolynomialGraph P U (e + f) where
  graph := (joinData C D).graph
  base := by rw [(joinData C D).base, C.base, D.base, inter_self]
  ambient_base := by
    intro z hz
    have h := C.ambient_base _ ((join_ambient C D z).mp hz).1
    change (fun j => z (leftIndex d e f (Fin.castAdd e j))) ∈ U at h
    change (fun j => z (Fin.castAdd (e+f) j)) ∈ U
    simpa only [leftIndex_old] using h
  equation := Fin.addCases (fun i => (C.equation i).rename (leftIndex d e f))
    (fun i => (D.equation i).rename (rightIndex d e f))
  regular := by
    intro z hz i
    have ha := (join_ambient C D z).mp hz
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.addCases_left, AtomPolynomial.rename_regular _ leftIndex_old] using C.regular _ ha.1 j
    · simpa only [Fin.addCases_right, AtomPolynomial.rename_regular _ rightIndex_old] using D.regular _ ha.2 j
  identity := by
    intro z hz i
    have ha := (join_ambient C D z).mp hz
    rw [join_equation]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.addCases_left, Fin.append_left, AtomPolynomial.rename_eval _ leftIndex_old]
      exact C.identity _ ha.1 j
    · simp only [Fin.addCases_right, Fin.append_right, AtomPolynomial.rename_eval _ rightIndex_old]
      exact D.identity _ ha.2 j

theorem join_left (C : PolynomialGraph P U e) (D : PolynomialGraph P U f)
    (p : AtomPolynomial (fun j => prefixCall e (P j))) (v : Space d → ℝ)
    (hp : C.Represents p v) :
    (C.join D).Represents (p.rename (leftIndex d e f)) v := by
  constructor
  · intro z hz
    rw [AtomPolynomial.rename_regular _ leftIndex_old]
    exact hp.1 _ ((join_ambient C D z).mp hz).1
  · intro x hx
    rw [AtomPolynomial.rename_eval _ leftIndex_old]
    change p.eval (fun i => Fin.append x ((joinData C D).graph.branch x) (leftIndex d e f i)) = _
    rw [(joinData C D).branch, leftIndex_append]
    exact hp.2 x hx

theorem join_right (C : PolynomialGraph P U e) (D : PolynomialGraph P U f)
    (p : AtomPolynomial (fun j => prefixCall f (P j))) (v : Space d → ℝ)
    (hp : D.Represents p v) :
    (C.join D).Represents (p.rename (rightIndex d e f)) v := by
  constructor
  · intro z hz
    rw [AtomPolynomial.rename_regular _ rightIndex_old]
    exact hp.1 _ ((join_ambient C D z).mp hz).2
  · intro x hx
    rw [AtomPolynomial.rename_eval _ rightIndex_old]
    change p.eval (fun i => Fin.append x ((joinData C D).graph.branch x) (rightIndex d e f i)) = _
    rw [(joinData C D).branch, rightIndex_append]
    exact hp.2 x hx

end PolynomialGraph
end Hilbert16.RawPackets.TerminalAtomicAssembly
