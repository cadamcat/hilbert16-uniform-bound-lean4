import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.ComparisonNonvacuity
import Hilbert16.CleanRoom.Calculus.DoublyExponentialCalculus
import Hilbert16.CleanRoom.Calculus.SingleFreeControlledWitness
import Hilbert16.CleanRoom.Calculus.SingleFreeSourceRooms
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.TargetNormalization
import Hilbert16.RequestRooms.AngularRooms
/-! # The prepared comparison on the doubly exponential real root -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Acceptance

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

private def singleFreeDemand {b : Space 0} (box : OrdinaryRoom 0 b) (ceiling : Fin 1 → ℝ)
    (positive : ∀ j, 0 < ceiling j) : PacketRequest 1 0 1 b :=
  { PacketRequest.empty box with
    maximumJoinEpsilon := fun j => min (1 / 2) (ceiling j)
    maximumJoinEpsilon_positive := fun j => lt_min (by norm_num) (positive j) }

private theorem singleFreeDemand_domains {b : Space 0} (box : OrdinaryRoom 0 b) (ceiling : Fin 1 → ℝ)
    (positive : ∀ j, 0 < ceiling j) : OrdinaryRequirementsAtGerm (singleFreeDemand box ceiling positive) := by
  simp [OrdinaryRequirementsAtGerm, singleFreeDemand, PacketRequest.empty]

/-- Every regime with one independent scale supplies arbitrarily late points of the free ray in
its actual free room, by inverting the path at the given anchor values.
Source: `02-flags.tex:288–304`, `04-calculus.tex:675–687,795–811`. -/
theorem singleFree_actual_times {Tag : Type} {m n : ℕ} {F : FlagSignature m 1} {b : Space n}
    {C : PacketCore Tag F n b} (A : PacketRegimeWitness C) :
    ∃ᶠ t : ℝ in atTop, (fun _ : Fin 1 => Real.exp (Real.exp t)) ∈ C.freeDomain := by
  let scale (a : ℕ) := A.flag.scale a (F.freeNode 0)
  have grows : Tendsto scale atTop atTop := A.flag.diverges _
  have times := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp grows)
  refine frequently_atTop.mpr fun t => ?_
  obtain ⟨a, positive, late⟩ :=
    ((grows.eventually_gt_atTop 1).and (times.eventually_ge_atTop t)).exists
  refine ⟨Real.log (Real.log (scale a)), late, ?_⟩
  have real : Real.exp (Real.exp (Real.log (Real.log (scale a)))) = scale a := by
    rw [Real.exp_log (Real.log_pos positive), Real.exp_log (zero_lt_one.trans positive)]
  have original : packetFreeInput (A.point a) = fun _ : Fin 1 => scale a := by
    funext j
    have only : j = 0 := Subsingleton.elim _ _
    subst j
    change A.point a (Fin.natAdd n 0) = A.flag.scale a (F.freeNode 0)
    rw [A.flag_scale, ← C.realScale_identity _ (A.admissible a)]
    exact (Target.independent C _ (A.admissible a) 0).symm
  rw [real, ← original]
  exact ((C.real_domain_product _).mp (A.admissible a)).2

/-- Given the actual square with zero backgrounds, an old free room containing the real
scale ray `exp(exp t)`, and the comparison property of its graph, construct the demand,
working family and admission, and evaluate the selected branch and its first-band mark at
cofinally many actual old-room samples.
Source: `04-calculus.tex:36–57,675–687,695–711,795–855`. -/
theorem doublyExponential_served {Tag : Type} {b : Space 0} {root : Space 1}
    {P : OrdinaryImplicitProblem Tag singleFreeSignature 0 1 b root}
    {system : RealSquarePacketSystem P} {room : PacketRealImplicitRoom system}
    {branch : RealOrdinaryBranch room.problem} {graph : LiftedImplicitGraph system room branch}
    {previous broadOrder identify : ℕ} (h : ComparisonGraphWith graph previous broadOrder identify)
    (box : OrdinaryRoom 0 b) (accuracy r : ℕ)
    (frame : ∀ y ∈ system.context.realDomain, system.context.realBackgroundFunction y = 0)
    (equation : ∀ y ∈ room.problem.sourceDomain, ∀ x ∈ Metric.closedBall root room.problem.radius,
      (system.field 0).value (realOrdinaryGraphInput y x) =
        (1 + Real.exp (-y 0)) * x 0 - Real.exp (-y 0))
    (old : ∀ t : ℝ, (fun _ : Fin 1 => Real.exp (Real.exp t)) ∈ system.context.freeDomain) :
    ∃ (W : PacketRequest 1 0 1 b) (A : ControlledPacketTests singleFreeSignature b W Unit)
      (mark : graph.Lift), AdmittedFamily branch A ∧
      ∃ᶠ t : ℝ in atTop, packetRealSourcePath (A.test ()) t ∈ graph.realDomain ∧
        mark = graph.realLift (packetRealSourcePath (A.test ()) t) ∧
        branch.value (packetRealSourcePath (A.test ()) t) 0 = doublyExponentialBranch t := by
  obtain ⟨ceiling, positive, serves⟩ := h.real_eventually accuracy r 0
  obtain ⟨W, N, prepared, serve⟩ :=
    serves (singleFreeDemand box ceiling positive) (singleFreeDemand_domains box ceiling positive)
      (by simp [singleFreeDemand, PacketRequest.empty]) fun j => min_le_right _ _
  have joins (j : Fin 1) : W.maximumJoinEpsilon j ≤ 1 / 2 :=
    (prepared.1.1.1.2.2.2.2.2.1 j).trans (min_le_left _ _)
  obtain ⟨i, G, order, weight, join, angular, background, width⟩ := singleFreeSourceRooms W joins
  let A := singleFreeConstantFamily W G order weight join background width
  obtain ⟨admitted, exactRoot⟩ :=
    doublyExponential_family_admission W G graph order weight join background width angular frame equation
      (fun t _ => old t)
  obtain ⟨marks, used⟩ := serve A admitted
  refine ⟨W, A, marks () true system.context.firstBand, admitted, ?_⟩
  refine (used () true).frequently.mono fun t ht => ?_
  have inside : packetFreeInput (packetRealSourcePath (A.test ()) t) ∈ system.context.freeDomain := by
    rw [singleFree_family_realInput W G order weight join background width t]
    exact old t
  obtain ⟨root, mark⟩ := ht inside
  exact ⟨root, mark, exactRoot t root⟩

#print axioms singleFree_actual_times
#print axioms doublyExponential_served

end Hilbert16.CleanRoom.Acceptance
