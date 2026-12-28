import Mathlib.Topology.LocallyConstant.Basic
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.GraphForwardCoverage
/-! # The common first-band mark on the retained real branch -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {system : RealSquarePacketSystem P}
  {room : PacketRealImplicitRoom system} {branch : RealOrdinaryBranch room.problem}

/-- The selected lift stays fixed along a continuous connected real path
in the graph room. Source: `04-calculus.tex:905–922,943–953`. -/
theorem realGraphMark_on_connected_path (graph : LiftedImplicitGraph system room branch)
    {I : Type} [TopologicalSpace I] [PreconnectedSpace I]
    (path : I → Space (n + k)) (cont : Continuous path)
    (room : ∀ t, path t ∈ graph.realDomain) (s t : I) :
    graph.realLift (path s) = graph.realLift (path t) := by
  have constant : IsLocallyConstant (graph.realLift ∘ path) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun v => by
      obtain ⟨W, openW, memW, same⟩ := graph.realLift_fixed (path v) (room v).1 (room v).2
      exact (cont.continuousAt.eventually (openW.mem_nhds memW)).mono (fun w h => same (path w) h)
  exact constant.apply_eq_of_preconnectedSpace s t

/-- A fixed real mark works on the whole forward ray of a controlled
member once its real path enters the graph room.
Source: `04-calculus.tex:675–687,839–855,905–922`. -/
theorem realGraphMark_on_forward_ray (graph : LiftedImplicitGraph system room branch)
    {R : PacketRequest m n k b} (test : PacketTest F n b R) (start : ℝ)
    (cont : ContinuousOn (packetRealSourcePath test) (Ioi start))
    (room : ∀ t, start < t → packetRealSourcePath test t ∈ graph.realDomain) :
    ∃ mark : graph.Lift, ∀ t, start < t → mark = graph.realLift (packetRealSourcePath test t) := by
  letI : PreconnectedSpace (Ioi start) := isPreconnected_iff_preconnectedSpace.mp isConnected_Ioi.isPreconnected
  let first : Ioi start := ⟨start + 1, by simp⟩
  refine ⟨graph.realLift (packetRealSourcePath test first), ?_⟩
  intro t ht
  exact realGraphMark_on_connected_path graph (fun v : Ioi start => packetRealSourcePath test v)
    (continuousOn_iff_continuous_restrict.mp cont) (fun v => room v v.property) first ⟨t, ht⟩

#print axioms realGraphMark_on_forward_ray

end Hilbert16.CleanRoom
