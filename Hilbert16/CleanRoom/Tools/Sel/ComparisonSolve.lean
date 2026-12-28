import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonSolve
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.GraphSelection
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PowerMovePrefix
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SolveStageCore
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AnchorTests
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.ReplayTube
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # The estimates on both sides of a regular solve, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:254–269,319–332,425–435,528–573`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)
  {TU : Type} {MU NU KU dU q : ℕ} {GU : FlagSignature MU KU} {bU : Space NU}
  {u : Space q} {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {BU : PacketRegimeWitness (YU 0).core}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {bW : Space NW}
  {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW u)}
  {BW : PacketRegimeWitness (YW 0).core}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 2500000 in

theorem comparedAtSel.solve (HU : StageHistory source YU BU)
    (HW : StageHistory source YW BW) (systems : HW.RegularSystems) (start : I.Earlier HW.endpoint)
    (idx : Fin q → Fin (dU + 1)) (reg : Stage.Regular YU idx)
    (ok : (Stage.solveWithRaws YU BU idx HU.ready reg).isSome)
    (sc : ℕ → ℕ) (hsc : StrictMono sc)
    (along : RegimeAt (((Stage.solveWithRaws YU BU idx HU.ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (BU.point (sc a))))
    (after : (HU.implicit idx reg ok sc hsc along).endpoint.Earlier D)
    (σ : Fin NU ↪ Fin NW) (count : NW = NU + R.mode.fresh)
    (base : ∀ i, bW (σ i) = bU i) (free : KW = KU)
    (retained : ∀ j, (σ j).val = R.mode.fresh + j.val) (hk : I.k = KW)
    {ρ : ℕ → ℝ} {time : ℕ → ℕ} {pw budget budget' cnt : ℕ} {γs : Fin cnt → Space MU}
    {old : J.Earlier HU.endpoint} {proj : CommonInputs J I 1}
    (reserve : budget' + pw + 3 ≤ budget)
    (prev : R.comparedAtSel fr start hk old
      ((HU.implicit_earlier idx reg ok sc hsc along).trans after)
      (HU.selectionWithUnknown HW σ count base free) proj time ρ pw budget γs)
    (τB : Fin (dU + 1) → Fin (dW + 1))
    (assigned : SlotSamples (passiveSigma σ q) (Fin.cast free.symm) τB BW.point
      (fun j => Fin.cast hk (R.retention.free (fr j))) (ρ ∘ I.indexAt HW.endpoint start)
      pw budget (fun i => (YU i).value) (fun i => (YW i).value)) :
    ∃ (regW : Stage.Regular YW (τB ∘ idx))
      (okW : (Stage.solveWithRaws YW BW (τB ∘ idx) HW.ready regW).isSome)
      (sw : ℕ → ℕ) (strict : StrictMono sw)
      (alongW : RegimeAt (((Stage.solveWithRaws YW BW (τB ∘ idx) HW.ready regW).get okW).scalar 0).core
        (fun a => eraseGraphState (BW.point (sw a)))),
      let U' := (HU.implicit idx reg ok sc hsc along).endpoint
      let W' := (HW.implicit (τB ∘ idx) regW okW sw strict alongW).endpoint
      let step := HW.implicit_earlier (τB ∘ idx) regW okW sw strict alongW
      let p : CommonInputs U' W' R.mode.fresh := ⟨σ, count, base, free⟩
      R.comparedAtSel fr (start.trans step) hk (old.trans (HU.implicit_earlier idx reg ok sc hsc along))
        after p proj (time ∘ sw) ρ pw budget' γs ∧
      SlotSamples σ (Fin.cast free.symm) τB alongW.choose.point
        (fun j => Fin.cast hk (R.retention.free (fr j))) (ρ ∘ I.indexAt W' (start.trans step))
        pw budget' (fun i => (U'.slots i).value) (fun i => (W'.slots i).value) ∧
      (∀ {O : Endpoint source} (dim : I.k = O.k),
        O.StableThrough HW.endpoint (fun j => Fin.cast dim (R.retention.free (fr j)))
          (ρ ∘ I.indexAt HW.endpoint start) pw →
        O.StableThrough W' (fun j => Fin.cast dim (R.retention.free (fr j)))
          (ρ ∘ I.indexAt W' (start.trans step)) pw) ∧
      ∀ {E : Endpoint source} (V : Segment X I E), V.retention = R.retention →
        ∀ trial order accuracy, pw ≤ trial → 2 + max (pw + 1) accuracy ≤ budget →
          order + accuracy ≤ budget →
          R.trialAtAnchorSel fr V HU.endpoint HW.endpoint ρ pw order accuracy NU NW idx (τB ∘ idx) ∧
          R.tubeAtAnchorSel fr V HU.endpoint U' HW.endpoint W' ρ pw trial order accuracy NU NW idx (τB ∘ idx) := by
  obtain ⟨ht, clock, _, lower, aligned, lim, unit, slots, inputs⟩ := prev
  let before := HU.selectionWithUnknown HW σ count base free
  have read : before.project = ⇑(select (passiveSigma σ q) (Fin.cast free.symm)) :=
    funext before.project_eq_select
  rw [read] at aligned
  obtain ⟨regW, okW, sw, strict, alongW, next, samples, points, move, following, trials⟩ :=
    R.replay_solve_with_tube_sel HU HW systems start idx reg ok sc hsc along after
      σ count base free retained hk (budget' := budget') (by omega) lim unit ht.tendsto_atTop
      aligned slots τB assigned
  let step := HW.implicit_earlier (τB ∘ idx) regW okW sw strict alongW
  let W' := (HW.implicit (τB ∘ idx) regW okW sw strict alongW).endpoint
  let U' := (HU.implicit idx reg ok sc hsc along).endpoint
  let p : CommonInputs U' W' R.mode.fresh := ⟨σ, count, base, free⟩
  have index : I.indexAt W' (start.trans step) = I.indexAt HW.endpoint start ∘ sw := by
    rw [Endpoint.indexAt_trans start step, HW.implicit_indexAt (τB ∘ idx) regW okW sw strict alongW step]
  have scale : ρ ∘ I.indexAt W' (start.trans step) = (ρ ∘ I.indexAt HW.endpoint start) ∘ sw :=
    congrArg (fun t => ρ ∘ t) index
  refine ⟨regW, okW, sw, strict, alongW, ?_, ?_, ?_, trials⟩
  · refine ⟨ht.comp strict, ?_, retained, lower, ?_, ?_, ?_, ?_, following old proj reserve inputs⟩
    · intro i
      rw [index]
      exact clock (sw i)
    · have eq : p.project = ⇑(select σ (Fin.cast free.symm)) := funext p.project_eq_select
      rw [eq]
      exact points
    · rw [scale]
      exact lim.comp strict.tendsto_atTop
    · rw [scale]
      exact strict.tendsto_atTop.eventually unit
    · rw [scale]
      exact next
  · rw [scale]
    exact samples
  · intro O dim prior
    rw [scale]
    intro Z first last hkZ
    exact (move (by omega)).2 dim prior first last hkZ

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.comparedAtSel.solve
