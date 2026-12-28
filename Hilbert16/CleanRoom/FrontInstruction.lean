import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.TubeAt
/-! # The common base read from the last instruction

The independent equations of a square use the same ordered
unknown block before and after the replay. Read the output
base at its actual position, after the solve.
Source: `05-elimination.tex:319–332,408–418,474–493,970–978`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r s : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E U : Endpoint source}
  {V : Segment X I E} {j : ℕ} {c : Change I.m I.k}

def Endpoint.ordinaryBase (E : Endpoint source) : OrdinaryBase := ⟨E.n, E.b⟩

theorem OrdinaryBase.insert {l n : ℕ} {u : ℝ} (a : Space n) (d : Space l) (σ : Fin n → Fin l)
      (size : l = n + 1) (order : ∀ i, (σ i).val = 1 + i.val)
      (base : ∀ i, d (σ i) = a i) (head : ∃ j, j.val = 0 ∧ d j = u) :
      (⟨l, d⟩ : OrdinaryBase) = OrdinaryBase.front u ⟨n, a⟩ := by
    subst l
    obtain ⟨j, zero, rfl⟩ := head
    obtain rfl : j = 0 := Fin.ext zero
    have eq : σ = Fin.succ := funext fun i => Fin.ext ((order i).trans (Nat.add_comm _ _))
    subst σ
    unfold OrdinaryBase.front
    apply congrArg (Sigma.mk (n + 1) : Space (n + 1) → OrdinaryBase)
    funext i
    refine Fin.cases (by simp) (fun j => ?_) i
    rw [Fin.cons_succ, base]

theorem CommonInputs.ordinaryBase (p : CommonInputs U E s) (keep : p.retains)
    (thick : s = 1) {u : ℝ} (first : ∃ j : Fin E.n, j.val = 0 ∧ E.b j = u) :
    E.ordinaryBase = OrdinaryBase.front u U.ordinaryBase := by
  exact OrdinaryBase.insert U.b E.b p.ordinary (p.count.trans (congrArg (U.n + ·) thick))
    (fun i => (keep i).trans (congrArg (· + i.val) thick)) p.base first

theorem Segment.last_of_change (hc : V.changes[j]? = some c) :
    E.instructions[V.boundary (j + 1) - 1]? = c.instructions.getLast? ∧
    0 < V.boundary (j + 1) := by
  obtain ⟨xs, last, eq, _⟩ := c.instructions_split
  have len := V.boundary_succ hc
  rw [eq, List.length_append, List.length_singleton] at len
  have step := V.instruction_inside (a := V.boundary (j + 1) - 1) hc (by omega) (by omega)
  refine ⟨?_, by omega⟩
  rw [step, eq, show V.boundary (j + 1) - 1 - V.boundary j = xs.length by omega,
    List.getElem?_append_right le_rfl, Nat.sub_self]
  simp [List.getLast?_append]

theorem Segment.solve_output {l q d : ℕ} {a : Space l} {v : Space q} {idx : Fin q → Fin (d + 1)}
    {t : Shape I.m I.k} (hc : V.changes[j]? = some c) (item : c.shape = some t)
    (last : E.instructions[V.boundary (j + 1) - 1]? = some (.solve a v idx)) :
    t.outputBase = some ((V.stage (j + 1)).ordinaryBase, q) := by
  obtain ⟨read, pos⟩ := Segment.last_of_change hc
  rw [← Change.outputBase item, ← read, last]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, point⟩ :=
    E.each_solve _ _ last l q d a v idx rfl
  rw [Nat.sub_add_cancel pos] at point
  rw [Segment.stage, point]
  rfl

#print axioms CommonInputs.ordinaryBase
#print axioms Segment.last_of_change
#print axioms Segment.solve_output

end Hilbert16.CleanRoom
