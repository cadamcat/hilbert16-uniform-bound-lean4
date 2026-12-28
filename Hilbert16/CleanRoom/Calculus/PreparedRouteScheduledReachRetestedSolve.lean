import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestAppendRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestRegular
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSolveCommon
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSolveNames
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSolveStage
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSolvedInputs
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZeroLimits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
/-! # Recomputing a retained regular solve on the tested chart -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T TU TW : Type} {m k n MU KU NU MW KW NW dU dW q : ℕ}
  {F : FlagSignature m k} {b : Space n} {P : RealPacketField T F n b}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {GU : FlagSignature MU KU} {GW : FlagSignature MW KW}
  {bU : Space NU} {bW : Space NW} {u : Space q}
  {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW u)}
  {BU : PacketRegimeWitness (YU 0).core} {BW : PacketRegimeWitness (YW 0).core}
  {freeU : Fin k ↪o Fin KU} {freeW : Fin k ↪o Fin KW}
  {HU : ScheduledPreparedChain source freeU YU BU} {HW : ScheduledPreparedChain source freeW YW BW}
  (p : ScheduledPreparedRetention HU.endpoint HW.endpoint)

private theorem select_unknown_block (σ : Fin NU ↪ Fin NW)
    (kept : ∀ i, p.ordinary (Fin.castAdd q i) = Fin.castAdd q (σ i))
    (unknown : ∀ j, p.ordinary (Fin.natAdd NU j) = Fin.natAdd NW j)
    (t : Space NW) (x : Space q) :
    coordinateSelector (𝕜 := ℝ) p.ordinary (Fin.append t x) = Fin.append (t ∘ σ) x := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · change Fin.append t x (p.ordinary (Fin.castAdd q i)) = _
    rw [kept, Fin.append_left, Fin.append_left]
    rfl
  · change Fin.append t x (p.ordinary (Fin.natAdd NU i)) = _
    rw [unknown, Fin.append_right, Fin.append_right]

/-- At the reached pair of squares, the limiting coefficients select
the refined regular branch. Its graph map compares on the common physical
room as the solved unknown converges to its base.
Source: `04-calculus.tex:197–241,675–687,943–953,1121–1133`. -/
theorem reach_retested_solve_from_common
    (laws : Route.ScheduledPreparedRouteLaws source)
    (idx : Fin q → Fin (dU+1)) (regular : Stage.Regular YU idx)
    (old : ScheduledPreparedRegularStep (Stage.system YU idx HU.solverReady regular) YU BU)
    {s : ℕ → ℕ} (strict : StrictMono s) (prior : p.SameStage (old.clock ∘ s) p.zeroCoefficients)
    (passive : p.Passive) :
    ∃ (regW : Stage.Regular YW (p.slot ∘ idx))
      (new : ScheduledPreparedRegularStep (Stage.system YW (p.slot ∘ idx) HW.solverReady regW) YW BW),
      ∃ out : ScheduledPreparedRetention (HU.implicit idx HU.solverReady regular old).endpoint
        (HW.implicit (p.slot ∘ idx) HW.solverReady regW new).endpoint,
        p.sameInsertion out ∧ out.SameStage (s ∘ new.clock) out.zeroCoefficients ∧
        ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∃ ε : ℝ, 0 < ε ∧
          ∀ x : Space (NW + KW), dist (packetOrdinaryInput x) bW < r →
            dist (packetFreeInput x) (packetFreeInput (new.regime.point a)) < ε →
            p.project ((new.scalarMap 0).map x) = (old.scalarMap 0).map (out.project x) := by
  obtain ⟨σ, base, shift, kept, unknown⟩ := p.split_unknowns passive
  have select := p.select_unknown_block σ kept unknown
  have regW := p.regular_of_retained_zero_coefficients idx regular (fun j => prior.arrays (idx j)) σ select
  obtain ⟨new⟩ := laws.solves HW (p.slot ∘ idx) regW
  let out := p.afterSolve old new σ base
  have points := p.solved_anchors_on_clock old new σ base kept prior
  obtain ⟨r, hr, room⟩ := p.solved_common old new out prior points rfl rfl
    (p.afterSolve_graphInput old new σ base kept unknown)
  have dimension : NW - NU = NW + q - (NU + q) := by omega
  have insertion : p.sameInsertion out :=
    ⟨HEq.rfl, HEq.rfl, p.afterSolve_passive old new passive σ base shift kept unknown, dimension⟩
  have common : out.SameStage (s ∘ new.clock) (fun _ => True) := by
    refine ⟨strict.comp new.strict, points, new.strict.tendsto_atTop.eventually prior.clock, ⟨r, hr, ?_⟩, fun _ => trivial⟩
    exact room.mono fun _ ⟨ε, positive, selected⟩ => ⟨ε, positive, fun x ord free => (selected x ord free).1⟩
  have stage : out.SameStage (s ∘ new.clock) out.zeroCoefficients :=
    ⟨common.strict, common.anchors, common.clock, common.common, common.zero_coefficients⟩
  refine ⟨regW, new, out, insertion, stage, r, hr, ?_⟩
  exact room.mono fun _ ⟨ε, positive, selected⟩ => ⟨ε, positive, fun x ord free => (selected x ord free).2⟩

private theorem append_retested_solve_in_room {idx : Fin q → Fin (dU+1)}
    {regU : Stage.Regular YU idx} {regW : Stage.Regular YW (p.slot ∘ idx)}
    (old : ScheduledPreparedRegularStep (Stage.system YU idx HU.solverReady regU) YU BU)
    (new : ScheduledPreparedRegularStep (Stage.system YW (p.slot ∘ idx) HW.solverReady regW) YW BW)
    (out : ScheduledPreparedRetention (HU.implicit idx HU.solverReady regU old).endpoint
      (HW.implicit (p.slot ∘ idx) HW.solverReady regW new).endpoint)
    {s : ℕ → ℕ} (prior : p.Chronological (old.clock ∘ s) (fun _ _ g => g.zeroCoefficients))
    (insertion : p.sameInsertion out)
    (stage : out.SameStage (s ∘ new.clock) out.zeroCoefficients)
    {r : ℝ} (hr : 0 < r)
    (room : ∀ᶠ a in atTop, ∃ ε : ℝ, 0 < ε ∧
      ∀ x : Space (NW + KW), dist (packetOrdinaryInput x) bW < r →
        dist (packetFreeInput x) (packetFreeInput (new.regime.point a)) < ε →
        p.project ((new.scalarMap 0).map x) = (old.scalarMap 0).map (out.project x)) :
    out.Chronological (s ∘ new.clock) (fun _ _ g => g.zeroCoefficients) := by
  obtain ⟨_, _, _, _, unknown⟩ := p.split_unknowns prior.2.1
  let oldInstruction := Instruction.solve bU u idx
  let newInstruction := Instruction.solve bW u (p.slot ∘ idx)
  have matched : p.step oldInstruction newInstruction := by
    right; right; right; right; left
    exact ⟨NU, NW, q, bU, bW, u, idx, rfl, rfl, rfl, rfl, unknown⟩
  let oldMap := (old.scalarMap 0).map
  let newMap := (new.scalarMap 0).map
  have near : ∀ᶠ a in atTop, packetOrdinaryInput (new.regime.point a) ∈ ball bW r :=
    new.regime.ordinary_converges.eventually (ball_mem_nhds _ hr)
  have ordCont : Continuous (packetOrdinaryInput : Space (NW + KW) → Space NW) :=
    continuous_pi fun i => continuous_apply (Fin.castAdd KW i)
  have freeCont : Continuous (packetFreeInput : Space (NW + KW) → Space KW) :=
    continuous_pi fun i => continuous_apply (Fin.natAdd NW i)
  have maps : ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (new.regime.point a),
      p.project (newMap x) = oldMap (out.project x) := by
    filter_upwards [room, near] with a atA nearA
    obtain ⟨ε, hε, compare⟩ := atA
    have readOrd := (ordCont.continuousAt (x := new.regime.point a)).eventually
      (isOpen_ball.mem_nhds nearA)
    have readFree := (freeCont.continuousAt (x := new.regime.point a)).eventually
      (ball_mem_nhds _ hε)
    filter_upwards [readOrd, readFree] with x hx hw
    exact compare x (mem_ball.mp hx) (mem_ball.mp hw)
  have continuous : ∀ᶠ a in atTop, ContinuousAt newMap (new.regime.point a) :=
    Eventually.of_forall fun a => ((new.scalarMap 0).analytic _ (new.regime.admissible a)).continuousAt
  obtain ⟨frozen, ordinary⟩ := new.solved_input_anchor_limits
  exact p.chronological_append_in_room out oldMap newMap old.strict new.strict
    prior stage insertion oldInstruction newInstruction rfl rfl matched
    (Eventually.of_forall fun _ => rfl) maps continuous ordinary (Eventually.of_forall frozen)

/-- A refined solve can be appended while the solved input approaches
the earlier ordinary base on its fixed independent free slice.
Source: `04-calculus.tex:675–687,943–953,1121–1133`;
`05-elimination.tex:254–269,319–332`. -/
theorem reach_retested_solve_chronological_in_room
    (laws : Route.ScheduledPreparedRouteLaws source)
    (idx : Fin q → Fin (dU+1)) (regular : Stage.Regular YU idx)
    (old : ScheduledPreparedRegularStep (Stage.system YU idx HU.solverReady regular) YU BU)
    {s : ℕ → ℕ} (strict : StrictMono s)
    (prior : p.Chronological (old.clock ∘ s) (fun _ _ g => g.zeroCoefficients)) :
    ∃ (regW : Stage.Regular YW (p.slot ∘ idx))
      (new : ScheduledPreparedRegularStep (Stage.system YW (p.slot ∘ idx) HW.solverReady regW) YW BW),
      ∃ out : ScheduledPreparedRetention (HU.implicit idx HU.solverReady regular old).endpoint
        (HW.implicit (p.slot ∘ idx) HW.solverReady regW new).endpoint,
        p.sameInsertion out ∧ out.Chronological (s ∘ new.clock) (fun _ _ g => g.zeroCoefficients) := by
  obtain ⟨regW, new, out, insertion, stage, r, hr, room⟩ :=
    p.reach_retested_solve_from_common laws idx regular old strict prior.1 prior.2.1
  exact ⟨regW, new, out, insertion, p.append_retested_solve_in_room old new out prior insertion stage hr room⟩

#print axioms reach_retested_solve_chronological_in_room

end Hilbert16.CleanRoom.ScheduledPreparedRetention
