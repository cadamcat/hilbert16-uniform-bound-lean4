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
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchLimit
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteFrozenLimit
import Hilbert16.CleanRoom.Calculus.PreparedRouteOrdinarySegment
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteRegularStep
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.LocalElimination.TestLaws
/-! # Ordinary tracking through a selected prepared regular graph -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {later : LaterWordsFamily}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {idx : Fin q → Fin (d + 1)}
  {ready : Stage.SolverReady Y} {reg : Stage.Regular Y idx}

/-- The selected graph sends the full class of ordinary tracking points
to tracking points on the old real chart. Its actual branch converges to
the regular root at the base, and the old free coordinates use the same
selected clock.
Source: `04-calculus.tex:561–586,675–687`; `05-elimination.tex:737–766`. -/
theorem prepared_regular_step_tracks
    (step : PreparedRegularStep (@later m n k b) (Stage.system Y idx ready reg) Y B)
    (zeroLimit : ∀ i, Tendsto (fun a => (Y (idx i)).value (B.point a)) atTop (𝓝 0))
    {x : ℕ → Space (n + k)} {s : ℕ → ℕ}
    (tracks : Tracks step.regime.point b x s)
    (inside : ∀ᶠ a in atTop, x a ∈ (step.slots 0).core.realDomain) :
    Tracks B.point (Fin.append b u) ((step.scalarMap 0).map ∘ x) (step.clock ∘ s) ∧
      ∀ᶠ a in atTop, (step.scalarMap 0).map (x a) ∈ (Y 0).core.realDomain := by
  let R := step.room.problem
  let reference (a : ℕ) := realOrdinaryGraphInput (x a) u
  have source : ∀ᶠ a in atTop, x a ∈ R.sourceDomain := inside.mono fun a h =>
    let room := (step.pulled 0).room h
    step.graph.source_room (x a) room.1 room.2
  have atRoot : u ∈ closedBall R.root R.radius := by
    change u ∈ closedBall step.room.problem.root step.room.problem.radius
    rw [step.room.root_eq]
    exact mem_closedBall_self R.radius_positive.le
  have context : ∀ᶠ a in atTop, reference a ∈ (Y 0).core.realDomain := by
    filter_upwards [source] with a ha
    have inRoom := step.room.context_room (x a) ha u (mem_closedBall_self R.radius_positive.le)
    change realOrdinaryGraphInput (x a) u ∈ (Y 0).core.realDomain
    exact inRoom
  have refOrd : Tendsto (fun a => packetOrdinaryInput (reference a)) atTop (𝓝 (Fin.append b u)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa only [reference, realOrdinaryGraphInput, packetOrdinaryInput, Fin.append_left] using tendsto_pi_nhds.mp tracks.2.1 i
    · simpa only [reference, realOrdinaryGraphInput, packetOrdinaryInput, Fin.append_left, Fin.append_right] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => u i) atTop (𝓝 (u i)))
  have refFree {ε : ℝ} (positive : 0 < ε) : ∀ᶠ a in atTop, ∀ i,
      |reference a (Fin.natAdd (n + q) i) - B.point (step.clock (s a)) (Fin.natAdd (n + q) i)| < ε := by
    filter_upwards [tracks.2.2 ε positive] with a ha j
    have close := ha j
    rw [step.regime_point] at close
    simpa only [reference, realOrdinaryGraphInput, eraseGraphState, packetFreeInput, Fin.append_right] using close
  have refTrack : Tracks B.point (Fin.append b u) reference (step.clock ∘ s) :=
    ⟨step.strict.tendsto_atTop.comp tracks.1, refOrd, fun _ => refFree⟩
  have common (i : Fin q) (W : PacketRegimeWitness (Y 0).core) :
      Tendsto (fun a => (Y (idx i)).value (W.point a)) atTop (𝓝 0) := by
    obtain ⟨L⟩ := limit_of_positive (Y (idx i)) (ready.1 (idx i)) (ready.2.1 (idx i))
    have conv (V : PacketRegimeWitness (Y 0).core) := OrdinaryPacketLimit.tendsto_of_frozen (A := V)
      L (ready.2.2.1 (idx i)) (fun _ _ => rfl) V.point id strictMono_id V.ordinary_converges (fun _ => rfl)
    have base := tendsto_nhds_unique (conv B) (zeroLimit i)
    simpa only [base] using conv W
  have residual : Tendsto (fun a => R.equation (Fin.append (x a) u)) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    refine (tendsto_of_common_prepared_limit (common i) reference (step.clock ∘ s) refTrack context).congr' ?_
    filter_upwards [context] with a ha
    change (Y (idx i)).value (reference a) = step.room.problem.equation (Fin.append (x a) u) i
    rw [step.room.actual_equation, RealSquarePacketSystem.equation_append,
      Stage.equation_value Y idx ready reg i _ ha]
  have gap : Tendsto (fun a => u - step.branch.value (x a)) atTop (𝓝 0) := by
    have correction := (R.linearization.symm.continuous.tendsto 0).comp residual
    rw [map_zero] at correction
    have bound := correction.norm.const_mul 2
    rw [norm_zero, mul_zero] at bound
    exact squeeze_zero_norm' (source.mono fun a ha =>
      realBranch_dist_le_residual step.branch ha atRoot) bound
  have branch : Tendsto (fun a => step.branch.value (x a)) atTop (𝓝 u) := by
    have undo := (tendsto_const_nhds (x := u)).sub gap
    simpa only [sub_zero, sub_sub_cancel] using undo
  have ordinary : Tendsto (fun a => packetOrdinaryInput ((step.scalarMap 0).map (x a)))
      atTop (𝓝 (Fin.append b u)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa only [PreparedRegularStep.scalarMap, Stage.PulledSlot.realPacketMap, realOrdinaryGraphInput,
        packetOrdinaryInput, Fin.append_left] using tendsto_pi_nhds.mp tracks.2.1 i
    · simpa only [PreparedRegularStep.scalarMap, Stage.PulledSlot.realPacketMap, realOrdinaryGraphInput,
        packetOrdinaryInput, Fin.append_left, Fin.append_right] using tendsto_pi_nhds.mp branch i
  refine ⟨⟨refTrack.1, ordinary, fun ε positive => ?_⟩,
    inside.mono fun a ha => (step.scalarMap 0).admissible (x a) ha⟩
  filter_upwards [refFree positive] with a ha i
  simpa only [Function.comp_apply, PreparedRegularStep.scalarMap, Stage.PulledSlot.realPacketMap,
    reference, realOrdinaryGraphInput, Fin.append_right] using ha i

#print axioms prepared_regular_step_tracks

end Hilbert16.CleanRoom.Route
