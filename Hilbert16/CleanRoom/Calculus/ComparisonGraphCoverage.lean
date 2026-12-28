import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketRealControls.PacketSourceAdmission
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagCalculus.TrialReference
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.GraphForwardCoverage
import Hilbert16.RequestRooms.AngularRooms
/-!
# The earlier forward coverage is met by a constant comparison plan

`GraphForwardCoverage` lets its prover choose the comparison plan before the families.
A plan comparing the constant zero admits no member, since every comparison of a
controlled family tends to infinity along each member. That statement therefore holds
for every graph and carries no coverage; the comparison graph is read instead.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {system : RealSquarePacketSystem P}
  {room : PacketRealImplicitRoom system} {branch : RealOrdinaryBranch room.problem}

/-- A controlled family covering the constant comparison `0` has no member. -/
theorem ControlledPacketTests.isEmpty_of_constant {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (covers : A.Covers [.constant 0]) : IsEmpty ι := by
  obtain ⟨d, hd, same⟩ := covers (.constant 0) (List.mem_singleton_self _)
  refine ⟨fun i => ?_⟩
  have h := A.comparisons_diverge i d hd
  rw [← same] at h
  change Tendsto (fun _ : ℝ => (0 : ℝ)) atTop atTop at h
  exact Filter.not_tendsto_const_atTop (0 : ℝ) atTop h

/-- The plan comparing the constant zero, on a request with `extra` further real jets. -/
def constantComparisonPlan (request : PacketRequest m n k b) (extra : ℕ) :
    QuantitativePacketPlan request where
  working := { request with jetOrder := request.jetOrder + extra }
  refines := by simp [PacketRequest.Refines]
  comparisons := [.constant 0]
  comparisons_clockFree := by simp [RateExpression.ClockFree]

/-- `GraphForwardCoverage` holds for every graph, by the constant comparison plan. -/
theorem graphForwardCoverage_of_constant_plan (graph : LiftedImplicitGraph system room branch) :
    GraphForwardCoverage graph := by
  refine ⟨0, fun request N _ => ⟨constantComparisonPlan request (N + 2), Nat.zero_le _, ?_, ?_⟩⟩
  · show N + request.jetOrder + 2 ≤ request.jetOrder + (N + 2)
    omega
  · intro ι tests covers _ _ _ _ _ _ _ _
    haveI := ControlledPacketTests.isEmpty_of_constant tests covers
    exact ⟨⟨[]⟩, fun i => isEmptyElim i, fun i => isEmptyElim i, fun i => isEmptyElim i,
      fun _ he => by simp at he,
      ⟨fun i => isEmptyElim i, fun i => isEmptyElim i, fun i => isEmptyElim i,
        fun a => isEmptyElim a.index⟩⟩

/-- The comparison graph gives the earlier forward coverage read by the stage; that
statement carries no coverage (`graphForwardCoverage_of_constant_plan`). -/
theorem ComparisonGraph.forwardCoverage {graph : LiftedImplicitGraph system room branch}
    (_ : ComparisonGraph graph) : GraphForwardCoverage graph :=
  graphForwardCoverage_of_constant_plan graph

#print axioms ControlledPacketTests.isEmpty_of_constant
#print axioms graphForwardCoverage_of_constant_plan
#print axioms ComparisonGraph.forwardCoverage

end Hilbert16.CleanRoom
