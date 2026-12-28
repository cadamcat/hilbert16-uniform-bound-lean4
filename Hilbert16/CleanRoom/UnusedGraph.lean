import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RootRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.SolveAnchor
import Hilbert16.CleanRoom.SolvedPrefix
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
import Hilbert16.CleanRoom.UnusedFree
import Hilbert16.CleanRoom.UnusedScales
import Hilbert16.CleanRoom.UnusedTransport
import Hilbert16.EliminationCharts.ImplicitGraphScales
import Hilbert16.LocalElimination.TestLaws
/-! # The real implicit branch ignores an unused free input

Holding the unknown at its first solved value gives a zero at the
second input. The real room contains this trial because the branch
lies in the fixed root ball. Uniqueness gives equality of the
unknowns, even for inputs in different components of the room.
Source: `04-calculus.tex:675–687,943–953,1107–1137`,
`05-elimination.tex:138–155,254–269,319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {idx : Fin q → Fin (d + 1)} {ready : Stage.SolverReady Y} {reg : Stage.Regular Y idx}
  {kept : Set (Fin k)} {x y : Space (n + k)}

theorem FreePair.insert (pair : FreePair kept x y) (z : Space q) :
    FreePair kept (realOrdinaryGraphInput x z) (realOrdinaryGraphInput y z) := by
  refine FreePair.of_blocks ?_ ?_
  · intro l
    refine Fin.addCases (fun t => ?_) (fun t => ?_) l
    · simp only [realOrdinaryGraphInput, Fin.append_left, packetOrdinaryInput, pair.ordinary]
    · simp only [realOrdinaryGraphInput, Fin.append_left, Fin.append_right]
  · intro l ne
    simp only [realOrdinaryGraphInput, Fin.append_right, packetFreeInput, pair.free _ ne]

theorem UnusedInputs.graph (h : UnusedInputs Y kept) (J : Stage.Solution Y idx ready reg)
    (hx : x ∈ (J.scalar 0).core.realDomain) (hy : y ∈ (J.scalar 0).core.realDomain)
    (pair : FreePair kept x y) : FreePair kept (J.input x) (J.input y) := by
  let z := J.2.1.value x
  let trial := realOrdinaryGraphInput y z
  have root : z ∈ closedBall u J.1.problem.radius := J.1.root_room J.2.1 (J.source_of_scalar hx)
  have room : trial ∈ (Y 0).core.realDomain := J.1.context_room y (J.source_of_scalar hy) z root
  have zeros (i : Fin q) : (Y (idx i)).value trial = 0 :=
    (h.1 _ _ (J.actual 0 hx).1 _ room (pair.insert z)).symm.trans (J.equations_zero hx i)
  have erased : eraseGraphState trial = y := by
    funext l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l <;>
      simp only [trial, eraseGraphState, realOrdinaryGraphInput, packetOrdinaryInput, packetFreeInput,
        Fin.append_left, Fin.append_right]
  have atRoot : Stage.graphState trial = z := by
    funext i
    simp only [trial, Stage.graphState, realOrdinaryGraphInput, Fin.append_left, Fin.append_right]
  have solved := J.input_of_zero (z := trial) (by rw [erased]; exact J.source_of_scalar hy)
    (by rwa [atRoot]) room zeros
  rw [erased] at solved
  rw [solved]
  exact pair.insert z

theorem UnusedInputs.solve (h : UnusedInputs Y kept) (J : Stage.Solution Y idx ready reg) :
    UnusedInputs J.scalar kept := by
  refine h.transport J.input (fun _ hx => (J.actual 0 hx).1) ?_
    (fun _ hx _ hy pair => h.graph J hx hy pair) ?_
  · intro x hx
    exact ((J.2.2.2.property.2.1 0).real x hx).2.2
  · intro i x hx y hy pair
    have dom := J.scalar_ready.2.2.2 i
    rw [(J.actual i (dom.symm.subset hx)).2, (J.actual i (dom.symm.subset hy)).2]
    exact h.1 i _ (J.actual 0 hx).1 _ (J.actual 0 hy).1 (h.graph J hx hy pair)

#print axioms UnusedInputs.graph
#print axioms UnusedInputs.solve

end Hilbert16.CleanRoom
