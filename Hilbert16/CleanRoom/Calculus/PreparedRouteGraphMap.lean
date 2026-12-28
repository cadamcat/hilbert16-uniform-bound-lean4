import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Equation
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.EquationAppend
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.ScalarGraphSources
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.SolveAnchor
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # The real map of a selected regular pullback -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Stage

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Metric

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {room : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch room.problem}
  {graph : LiftedImplicitGraph S room branch}
  {old : RealPacketField Tag F (n + q) (Fin.append b u)} {out : RealPacketField graph.Lift F n b}

/-- The selected pullback supplies the real chart map. This uses the
branch, the old-domain inclusion, the pulled value and scales.
Source: `04-calculus.tex:210–241,675–687,943–953,1068–1105`. -/
def PulledSlot.realPacketMap (pulled : PulledSlot graph old out.core) : RealPacketMap old out where
  map x := realOrdinaryGraphInput x (branch.value x)
  analytic x hx := by
    have inside := pulled.room hx
    exact analyticAt_realOrdinaryGraphInput (branch.analytic x (graph.source_room x inside.1 inside.2))
  admissible x hx := (pulled.real x hx).1
  actual_pullback x hx := by
    have before := (out.core.realFunction_identity x hx).symm.trans (out.actual x hx)
    exact Complex.ofReal_injective (before.symm.trans (pulled.real x hx).2.1)
  oldNode := (OrderIso.refl _).toOrderEmbedding
  oldFree := Function.Embedding.refl _
  free_node _ := rfl
  free_input x _ i := by
    change (realOrdinaryGraphInput x (branch.value x)) (Fin.natAdd (n + q) i) = x (Fin.natAdd n i)
    simp only [realOrdinaryGraphInput, Fin.append_right, packetFreeInput]
  current_scale x hx i := by
    have scale : out.scale x i = out.core.realScaleFunction x i := by
      simp only [RealPacketField.scale, dif_pos hx]
      exact (out.core.realScale_identity x hx i).symm
    exact scale.trans (congrFun (pulled.real x hx).2.2 i)

/-- At an actual selected zero in the regular ball, the branch recovers
the discarded ordinary coordinates.
Source: `04-calculus.tex:675–687`; `05-elimination.tex:256–262,319–332`. -/
theorem graphInput_of_equation_zero
    {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
    {indices : Fin q → Fin (d + 1)} {ready : SolverReady Y} {reg : Regular Y indices}
    {room : PacketRealImplicitRoom (system Y indices ready reg)} {branch : RealOrdinaryBranch room.problem}
    {x : Space ((n + q) + k)} (source : eraseGraphState x ∈ room.problem.sourceDomain)
    (near : graphState x ∈ closedBall u room.problem.radius) (inside : x ∈ (Y 0).core.realDomain)
    (zero : ∀ i, (Y (indices i)).value x = 0) :
    realOrdinaryGraphInput (eraseGraphState x) (branch.value (eraseGraphState x)) = x := by
  have equation : room.problem.equation (Fin.append (eraseGraphState x) (graphState x)) = 0 := by
    rw [room.actual_equation]
    funext i
    rw [RealSquarePacketSystem.equation_append, graphInput_erase, equation_value Y indices ready reg i x inside]
    exact zero i
  have nearRoot : graphState x ∈ closedBall room.problem.root room.problem.radius := by
    rw [room.root_eq]
    exact near
  rw [← branch.unique _ source _ nearRoot equation, graphInput_erase]

/-- The anchored map uses the same selected graph and existing projected
regime. The branch must give the old unknowns at these actual hits.
Source: `04-calculus.tex:675–687,943–953`; `05-elimination.tex:256–262,1098–1125`. -/
def PulledSlot.anchoredPacketMap (pulled : PulledSlot graph old out.core)
    (before : PacketRegimeWitness old.core) (after : PacketRegimeWitness out.core)
    (sub : ℕ → ℕ) (strict : StrictMono sub)
    (projected : ∀ a, after.point a = eraseGraphState (before.point (sub a)))
    (hit : ∀ a, branch.value (after.point a) = graphState (before.point (sub a))) : AnchoredPacketMap old before out where
  toRealPacketMap := pulled.realPacketMap
  anchors := after
  subsequence := sub
  strictMono := strict
  exact_hit a := by
    change realOrdinaryGraphInput (after.point a) (branch.value (after.point a)) = _
    rw [hit a, projected a, graphInput_erase]

#print axioms PulledSlot.realPacketMap
#print axioms graphInput_of_equation_zero
#print axioms PulledSlot.anchoredPacketMap

end Hilbert16.CleanRoom.Stage
