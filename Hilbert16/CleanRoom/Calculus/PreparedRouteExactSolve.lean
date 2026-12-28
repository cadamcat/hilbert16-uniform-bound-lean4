import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PreparedRouteGraphMap
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RegimeGraph
import Hilbert16.CleanRoom.SolveAnchor
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # Exact anchor continuation on the selected regular branch -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom.Stage

open Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {indices : Fin q → Fin (d + 1)} {ready : SolverReady Y} {reg : Regular Y indices}
  {room : PacketRealImplicitRoom (system Y indices ready reg)} {branch : RealOrdinaryBranch room.problem}
  {graph : LiftedImplicitGraph (system Y indices ready reg) room branch}
  {out : RealPacketField graph.Lift F n b}

/-- If the selected equations vanish on a tail, the projected regime of
the chosen graph reads the old anchors exactly after a further tail cut.
Source: `04-calculus.tex:675–687,943–953`; `05-elimination.tex:256–262,319–332,1098–1125`. -/
theorem PulledSlot.exists_exactMap
    (pulled : PulledSlot graph (Y 0) out.core) (before : PacketRegimeWitness (Y 0).core)
    (sub : ℕ → ℕ) (strict : StrictMono sub)
    (along : RegimeAt out.core (fun a => eraseGraphState (before.point (sub a))))
    (zero : ∀ᶠ a in atTop, ∀ i, (Y (indices i)).value (before.point a) = 0) :
    ∃ M : AnchoredPacketMap (Y 0) before out,
      M.toRealPacketMap = pulled.realPacketMap ∧
      ∀ a, M.anchors.point a = eraseGraphState (before.point (M.subsequence a)) := by
  have conv : Tendsto (fun a => graphState (before.point a)) atTop (𝓝 u) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [graphState, Fin.append_right] using
      tendsto_pi_nhds.mp before.ordinary_converges (Fin.natAdd n i)
  have near := conv.eventually (closedBall_mem_nhds u room.problem.radius_positive)
  obtain ⟨N, tail⟩ := eventually_atTop.mp (strict.tendsto_atTop.eventually (zero.and near))
  let shift := fun a => a + N
  have grow : StrictMono shift := fun _ _ hab => Nat.add_lt_add_right hab _
  let after := Hilbert16.CleanRoom.reindex along.choose shift grow
  have projected (a : ℕ) : after.point a = eraseGraphState (before.point (sub (shift a))) :=
    congrFun along.choose_spec (shift a)
  refine ⟨{
    toRealPacketMap := pulled.realPacketMap
    anchors := after
    subsequence := sub ∘ shift
    strictMono := strict.comp grow
    exact_hit := ?_
  }, rfl, projected⟩
  intro a
  have mem := after.admissible a
  rw [projected] at mem
  have inside := pulled.room mem
  have good := tail (shift a) (Nat.le_add_left _ _)
  change realOrdinaryGraphInput (after.point a) (branch.value (after.point a)) = before.point (sub (shift a))
  rw [projected]
  exact graphInput_of_equation_zero (graph.source_room _ inside.1 inside.2)
    good.2 (before.admissible _) good.1

#print axioms PulledSlot.exists_exactMap

end Hilbert16.CleanRoom.Stage
