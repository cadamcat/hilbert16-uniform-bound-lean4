import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OneScaleControlledTests
import Hilbert16.Blueprint.FlagCalculus.OrdinaryRoomStrips
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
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
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RootRoom
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.SingleFreeGlobalRules
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.DoublyExponentialCalculus
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.RequestRooms.AngularRooms
/-! # A controlled family for the doubly exponential scale -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Acceptance

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.InversePackets.DatumEstimates
open scoped Topology

private def emptyOrdinary (b : Space 0) (N : ℕ) (s : ℝ) : OrdinaryTest 0 b N where
  domain := univ
  domain_open := isOpen_univ
  value := fun _ => 0
  holomorphic := analyticOnNhd_const
  real_symmetric := fun _ _ _ => Subsingleton.elim _ _
  start := s
  halfWidth := 1
  halfWidth_positive := one_pos
  forward_domain := fun _ _ _ => mem_univ _
  real_reference := fun _ => b
  real_agreement := fun _ _ => Subsingleton.elim _ _
  return_to_germ := by
    rw [show (fun j => (b j : ℂ)) = (0 : ComplexSpace 0) from Subsingleton.elim _ _]
    exact tendsto_const_nhds
  slow_jets := fun j => j.elim0

private def singletonOrdinary (b : Space 0) (N : ℕ) (s : ℝ) : ControlledFamily Unit 0 b N where
  test := fun _ => emptyOrdinary b N s
  backgroundCount := 0
  background := fun _ j => j.elim0
  commonBound := 1
  commonBound_positive := one_pos
  background_bound := fun _ j => j.elim0
  smallJetModulus := fun _ => 0
  modulus_nonnegative := fun _ => le_rfl
  modulus_zero := tendsto_const_nhds
  jet_bound := fun _ j => j.elim0
  individual_return := fun _ _ center _ => ⟨s, fun _ _ => center⟩

variable {b : Space 0} (R : PacketRequest 1 0 1 b) {pathIndex : ℕ}
  (G : AngularGeometry (singleFreePath pathIndex))

/-- The literal single-scale exponential path with no ordinary inputs. A working anchor
above both starts leaves the requested backstep in the genuine angular domain.
Source: `02-flags.tex:288–294,581–634`, `03-separation.tex:91–112`, `04-calculus.tex:46–57`. -/
def singleFreeConstantTest (order : R.jetOrder + R.taylorOrder ≤ G.jetOrder)
    (weight : R.minimumSideWeight ≤ G.sideWeight) (join : ∀ j, G.epsilon j ≤ R.maximumJoinEpsilon j) :
    PacketTest singleFreeSignature 0 b R where
  path := singleFreePath pathIndex
  ordinary := emptyOrdinary b R.jetOrder G.commonStart
  workingAnchor := max (singleFreePath pathIndex).anchor G.commonStart + R.backstep + 1
  working_anchor_after_tuning := by
    linarith [le_max_left (singleFreePath pathIndex).anchor G.commonStart, R.backstep_nonnegative]
  geometry := G.restrictStart
    (max (singleFreePath pathIndex).anchor G.commonStart + R.backstep + 1 - R.backstep)
    (by linarith [le_max_right (singleFreePath pathIndex).anchor G.commonStart])
  geometry_order := order
  side_weight_guard := weight
  join_epsilon_guard := join
  full_ordinary_range := fun _ _ _ _ _ => ⟨mem_univ _, by
    change (0 : ComplexSpace 0) ∈ R.ordinary.larger
    rw [show (0 : ComplexSpace 0) = (fun j => (b j : ℂ)) from Subsingleton.elim _ _]
    exact R.ordinary.closure_inside (subset_closure R.ordinary.contains_germ)⟩
  backstep_room := by
    change G.commonStart ≤ _
    linarith [le_max_right (singleFreePath pathIndex).anchor G.commonStart]
  path_backstep := by
    linarith [G.path_start, le_max_right (singleFreePath pathIndex).anchor G.commonStart]
  geometry_backstep := rfl

/-- The actual singleton controlled family uses the given one-scale angular geometry with
zero background and the constant ordinary input. All common ordinary and cap controls
are computed here. Source: `02-flags.tex:288–294,470–487`, `04-calculus.tex:46–57`. -/
def singleFreeConstantFamily (order : R.jetOrder + R.taylorOrder ≤ G.jetOrder)
    (weight : R.minimumSideWeight ≤ G.sideWeight) (join : ∀ j, G.epsilon j ≤ R.maximumJoinEpsilon j)
    (background : ∀ sign j l z, z ∈ (G.room sign j).domain → (G.determination sign j).background z l = 0)
    (width : ∀ sign j z, z ∈ (G.room sign j).domain → |z.im| < 1) :
    ControlledPacketTests singleFreeSignature b R Unit := by
  let T := singleFreeConstantTest R G order weight join
  have rules : FollowsFreeRules T.path := followsFreeRules_single_exp T.path (fun _ => rfl) rfl
  have sub (sign : Bool) (j : Fin 1) :
      (T.geometry.room sign j).domain ⊆ (G.room sign j).domain :=
    fun _ hz => G.restrictStart_domain_subset
      (max (singleFreePath pathIndex).anchor G.commonStart + R.backstep + 1 - R.backstep)
      (by linarith [le_max_right (singleFreePath pathIndex).anchor G.commonStart]) hz
  refine oneScaleControlledTests (fun _ : Unit => T) (fun _ => rules)
    (singletonOrdinary b R.jetOrder G.commonStart) (fun _ => rfl)
    1 G.constant one_pos (fun _ j => j.elim0) (fun _ => le_rfl)
    G.error (fun _ _ => le_rfl) (fun _ sign j l z hz => background sign j l z (sub sign j hz))
    (fun _ _ _ => rfl)
    G.polylogPower (fun _ => le_rfl) G.bufferPower (fun _ => le_rfl)
    (fun _ => ⟨fun _ _ _ _ => mem_univ _, fun sign j z hz => width sign j z (sub sign j hz)⟩) (-(singleFreePath pathIndex).anchor) (fun _ => by
      change -(-(singleFreePath pathIndex).anchor) ≤ (singleFreePath pathIndex).anchor
      rw [neg_neg])
    ⟨0, ?_⟩ ⟨0, ?_⟩ ⟨0, le_rfl, fun _ _ _ j => j.elim0⟩
  · intro _ _ _ z _ _ _
    change Real.log (max 1 ‖deriv (fun _ : ℂ => (0 : ComplexSpace 0)) z‖) ≤ 0 * _
    rw [deriv_const]
    simp only [norm_zero, max_eq_left zero_le_one, Real.log_one, zero_mul, le_refl]
  · intro _ _ _ z _ _ _
    change ‖(0 : ComplexSpace 0) - fun j => (b j : ℂ)‖ ≤ 0 * |z.im|
    rw [show (fun j => (b j : ℂ)) = (0 : ComplexSpace 0) from Subsingleton.elim _ _]
    simp

/-- The literal single-scale exponential path with no ordinary inputs, whose constant
ordinary input starts at a prescribed earlier column. A working anchor above both starts
leaves the requested backstep in the genuine angular domain.
Source: `02-flags.tex:288–294,581–634`, `03-separation.tex:91–112`, `04-calculus.tex:46–57`. -/
def singleFreeStartTest (s : ℝ) (early : s ≤ G.commonStart) (order : R.jetOrder + R.taylorOrder ≤ G.jetOrder)
    (weight : R.minimumSideWeight ≤ G.sideWeight) (join : ∀ j, G.epsilon j ≤ R.maximumJoinEpsilon j) :
    PacketTest singleFreeSignature 0 b R where
  path := singleFreePath pathIndex
  ordinary := emptyOrdinary b R.jetOrder s
  workingAnchor := max (singleFreePath pathIndex).anchor G.commonStart + R.backstep + 1
  working_anchor_after_tuning := by
    linarith [le_max_left (singleFreePath pathIndex).anchor G.commonStart, R.backstep_nonnegative]
  geometry := G.restrictStart
    (max (singleFreePath pathIndex).anchor G.commonStart + R.backstep + 1 - R.backstep)
    (by linarith [le_max_right (singleFreePath pathIndex).anchor G.commonStart])
  geometry_order := order
  side_weight_guard := weight
  join_epsilon_guard := join
  full_ordinary_range := fun _ _ _ _ _ => ⟨mem_univ _, by
    change (0 : ComplexSpace 0) ∈ R.ordinary.larger
    rw [show (0 : ComplexSpace 0) = (fun j => (b j : ℂ)) from Subsingleton.elim _ _]
    exact R.ordinary.closure_inside (subset_closure R.ordinary.contains_germ)⟩
  backstep_room := by
    change s ≤ _
    linarith [early, le_max_right (singleFreePath pathIndex).anchor G.commonStart]
  path_backstep := by
    linarith [G.path_start, le_max_right (singleFreePath pathIndex).anchor G.commonStart]
  geometry_backstep := rfl

/-- The singleton controlled family on the given one-scale angular geometry with zero
background and the constant ordinary input started at a prescribed earlier column. All common
ordinary and cap controls are computed here. Source: `02-flags.tex:288–294,470–487`, `04-calculus.tex:46–57`. -/
def singleFreeStartFamily (s : ℝ) (early : s ≤ G.commonStart) (order : R.jetOrder + R.taylorOrder ≤ G.jetOrder)
    (weight : R.minimumSideWeight ≤ G.sideWeight) (join : ∀ j, G.epsilon j ≤ R.maximumJoinEpsilon j)
    (background : ∀ sign j l z, z ∈ (G.room sign j).domain → (G.determination sign j).background z l = 0)
    (width : ∀ sign j z, z ∈ (G.room sign j).domain → |z.im| < 1) :
    ControlledPacketTests singleFreeSignature b R Unit := by
  let T := singleFreeStartTest R G s early order weight join
  have rules : FollowsFreeRules T.path := followsFreeRules_single_exp T.path (fun _ => rfl) rfl
  have sub (sign : Bool) (j : Fin 1) :
      (T.geometry.room sign j).domain ⊆ (G.room sign j).domain :=
    fun _ hz => G.restrictStart_domain_subset
      (max (singleFreePath pathIndex).anchor G.commonStart + R.backstep + 1 - R.backstep)
      (by linarith [le_max_right (singleFreePath pathIndex).anchor G.commonStart]) hz
  refine oneScaleControlledTests (fun _ : Unit => T) (fun _ => rules)
    (singletonOrdinary b R.jetOrder s) (fun _ => rfl)
    1 G.constant one_pos (fun _ j => j.elim0) (fun _ => le_rfl)
    G.error (fun _ _ => le_rfl) (fun _ sign j l z hz => background sign j l z (sub sign j hz))
    (fun _ _ _ => rfl)
    G.polylogPower (fun _ => le_rfl) G.bufferPower (fun _ => le_rfl)
    (fun _ => ⟨fun _ _ _ _ => mem_univ _, fun sign j z hz => width sign j z (sub sign j hz)⟩) (-(singleFreePath pathIndex).anchor) (fun _ => by
      change -(-(singleFreePath pathIndex).anchor) ≤ (singleFreePath pathIndex).anchor
      rw [neg_neg])
    ⟨0, ?_⟩ ⟨0, ?_⟩ ⟨0, le_rfl, fun _ _ _ j => j.elim0⟩
  · intro _ _ _ z _ _ _
    change Real.log (max 1 ‖deriv (fun _ : ℂ => (0 : ComplexSpace 0)) z‖) ≤ 0 * _
    rw [deriv_const]
    simp only [norm_zero, max_eq_left zero_le_one, Real.log_one, zero_mul, le_refl]
  · intro _ _ _ z _ _ _
    change ‖(0 : ComplexSpace 0) - fun j => (b j : ℂ)‖ ≤ 0 * |z.im|
    rw [show (fun j => (b j : ℂ)) = (0 : ComplexSpace 0) from Subsingleton.elim _ _]
    simp

/-- The constant ordinary family has every finite real-jet and Taylor control.
Source: `04-calculus.tex:46–57,795–811`. -/
theorem emptyOrdinary_controls (A : ControlledPacketTests singleFreeSignature b R Unit) :
    Nonempty (OrdinaryTaylorControl A R.taylorOrder) := by
  refine ⟨⟨1, one_pos, fun _ => ⟨fun _ => 0, fun _ => le_rfl, tendsto_const_nhds⟩,
    fun _ j => j.elim0, fun _ _ j => j.elim0, fun _ _ _ j => j.elim0⟩⟩

/-- The literal free input of the singleton family on the real ray. -/
theorem singleFree_family_realInput (order : R.jetOrder + R.taylorOrder ≤ G.jetOrder)
    (weight : R.minimumSideWeight ≤ G.sideWeight) (join : ∀ j, G.epsilon j ≤ R.maximumJoinEpsilon j)
    (background : ∀ sign j l z, z ∈ (G.room sign j).domain → (G.determination sign j).background z l = 0)
    (width : ∀ sign j z, z ∈ (G.room sign j).domain → |z.im| < 1) (t : ℝ) :
    packetFreeInput (n := 0)
      (packetRealSourcePath ((singleFreeConstantFamily R G order weight join background width).test ()) t) =
        fun _ : Fin 1 => Real.exp (Real.exp t) := by
  funext j
  change (Fin.append b (fun _ : Fin 1 => (Complex.exp (Complex.exp (t : ℂ))).re)) (Fin.natAdd 0 j) = _
  rw [Fin.append_right, ← Complex.ofReal_exp, Complex.exp_ofReal_re]

/-- On the one-free-scale chart the constructed family has the actual zero reference
background. Its real free scale `exp(exp t)` stays in the old free room from the backstep.
Source: `04-calculus.tex:36–57,795–811`. -/
theorem singleFree_family_admission {Tag : Type} {q : ℕ} {root : Space q}
    {P : OrdinaryImplicitProblem Tag singleFreeSignature 0 q b root}
    {system : RealSquarePacketSystem P} {room : PacketRealImplicitRoom system}
    (branch : RealOrdinaryBranch room.problem)
    (order : R.jetOrder + R.taylorOrder ≤ G.jetOrder) (weight : R.minimumSideWeight ≤ G.sideWeight)
    (join : ∀ j, G.epsilon j ≤ R.maximumJoinEpsilon j)
    (background : ∀ sign j l z, z ∈ (G.room sign j).domain → (G.determination sign j).background z l = 0)
    (width : ∀ sign j z, z ∈ (G.room sign j).domain → |z.im| < 1)
    (angular : (singleFreeConstantTest R G order weight join).InAngularRoomsAt ⟨G.sideWeight, G.epsilon⟩)
    (frame : ∀ y ∈ system.context.realDomain, system.context.realBackgroundFunction y = 0)
    (old : ∀ t : ℝ, (singleFreeConstantTest R G order weight join).workingAnchor - R.backstep ≤ t →
      (fun _ : Fin 1 => Real.exp (Real.exp t)) ∈ system.context.freeDomain) :
    AdmittedFamily branch (singleFreeConstantFamily R G order weight join background width) := by
  let A := singleFreeConstantFamily R G order weight join background width
  refine ⟨⟨⟨G.sideWeight, G.epsilon⟩, weight, fun _ => angular⟩, A.cap_control, emptyOrdinary_controls R A, ?_, ?_,
    fun _ => .of_last singleFreeSequence (fun l => by rw [Subsingleton.elim l 0]; rfl)
      (fun _ _ => rfl) (fun _ => rfl), slowForward_of_empty A,
    fun _ => .of_last singleFreeSequence (fun l => by rw [Subsingleton.elim l 0]; rfl) (fun _ _ => rfl) (fun _ => rfl)
      ?_, floorAfterStarts_of_le_one le_rfl A⟩
  · intro i t _ target
    exact (frame _ (room.context_room _ target _ (room.root_room branch target))).symm
  · intro i t late
    rw [singleFree_family_realInput R G order weight join background width t]
    exact old t late
  · change (pathIndex : ℝ) + 1 < max (singleFreePath pathIndex).anchor G.commonStart + R.backstep + 1 - R.backstep
    have anchor : (singleFreePath pathIndex).anchor = (pathIndex : ℝ) + 3 := rfl
    linarith [le_max_left (singleFreePath pathIndex).anchor G.commonStart]

/-- The single-scale family admits the regular square whose actual real equation is
`(1 + exp(-S)) x - exp(-S)` and whose backgrounds vanish. The geometry is given in the
request's working rooms. The equation identifies the selected real branch on that very
family. Source: `04-calculus.tex:675–687,695–711,795–855`. -/
theorem doublyExponential_family_admission {Tag : Type} {root : Space 1}
    {P : OrdinaryImplicitProblem Tag singleFreeSignature 0 1 b root}
    {system : RealSquarePacketSystem P} {room : PacketRealImplicitRoom system}
    {branch : RealOrdinaryBranch room.problem} (graph : LiftedImplicitGraph system room branch)
    (order : R.jetOrder + R.taylorOrder ≤ G.jetOrder) (weight : R.minimumSideWeight ≤ G.sideWeight)
    (join : ∀ j, G.epsilon j ≤ R.maximumJoinEpsilon j)
    (background : ∀ sign j l z, z ∈ (G.room sign j).domain → (G.determination sign j).background z l = 0)
    (width : ∀ sign j z, z ∈ (G.room sign j).domain → |z.im| < 1)
    (angular : (singleFreeConstantTest R G order weight join).InAngularRoomsAt ⟨G.sideWeight, G.epsilon⟩)
    (frame : ∀ y ∈ system.context.realDomain, system.context.realBackgroundFunction y = 0)
    (equation : ∀ y ∈ room.problem.sourceDomain, ∀ x ∈ Metric.closedBall root room.problem.radius,
      (system.field 0).value (realOrdinaryGraphInput y x) =
        (1 + Real.exp (-y 0)) * x 0 - Real.exp (-y 0))
    (old : ∀ t : ℝ, (singleFreeConstantTest R G order weight join).workingAnchor - R.backstep ≤ t →
      (fun _ : Fin 1 => Real.exp (Real.exp t)) ∈ system.context.freeDomain) :
    let A := singleFreeConstantFamily R G order weight join background width
    AdmittedFamily branch A ∧ ∀ t : ℝ,
      packetRealSourcePath (A.test ()) t ∈ graph.realDomain →
      branch.value (packetRealSourcePath (A.test ()) t) 0 = doublyExponentialBranch t := by
  let A := singleFreeConstantFamily R G order weight join background width
  refine ⟨singleFree_family_admission R G branch order weight join background width angular frame old, ?_⟩
  intro t target
  let y := packetRealSourcePath (A.test ()) t
  have hy := graph.source_room y target.1 target.2
  have actual := congrFun (branch.equation y hy) (0 : Fin 1)
  rw [room.actual_equation, system.equation_append, equation y hy _ (room.root_room branch hy)] at actual
  have free : y 0 = Real.exp (Real.exp t) :=
    congrFun (singleFree_family_realInput R G order weight join background width t) 0
  rw [free] at actual
  change branch.value y 0 = doublyExponentialBranch t
  rw [doublyExponentialBranch, eq_div_iff (by positivity : 1 + Real.exp (-Real.exp (Real.exp t)) ≠ 0), mul_comm]
  exact sub_eq_zero.mp actual

#print axioms singleFreeConstantTest
#print axioms singleFreeConstantFamily
#print axioms emptyOrdinary_controls
#print axioms singleFree_family_admission
#print axioms singleFree_family_realInput
#print axioms doublyExponential_family_admission

end Hilbert16.CleanRoom.Acceptance
