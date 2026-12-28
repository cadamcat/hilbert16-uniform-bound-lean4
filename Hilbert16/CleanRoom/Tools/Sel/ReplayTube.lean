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
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.GraphSelection
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.ImplicitMove
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.InputSolve
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PairedMove
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.PowerMovePrefix
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplayImplicitAlong
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.ReplayTube
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SolveStageCore
import Hilbert16.CleanRoom.SolvedPrefix
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StableStep
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AnchorTests
import Hilbert16.CleanRoom.Tools.Sel.CompareAdmit
import Hilbert16.CleanRoom.Tools.Sel.GraphTubePair
import Hilbert16.CleanRoom.Tools.Sel.InputComparison
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.SelectedComparison
import Hilbert16.CleanRoom.Tools.Sel.TrialGeometry
import Hilbert16.CleanRoom.Tools.Sel.TrialToTube
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackedRegime
/-! # The common tube produced during chronological replay, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:254–262,319–332,425–435,528–573`.  -/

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

theorem replay_solve_with_tube_sel (HU : StageHistory source YU BU)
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
    (hbudget : budget' + pw + 2 ≤ budget)
    (lim : Tendsto (ρ ∘ I.indexAt HW.endpoint start) atTop (𝓝 0))
    (unit : ∀ᶠ i in atTop, 0 < (ρ ∘ I.indexAt HW.endpoint start) i ∧
      (ρ ∘ I.indexAt HW.endpoint start) i ≤ 1)
    (ht : Tendsto time atTop atTop)
    (aligned : ∀ᶠ i in atTop, select (passiveSigma σ q) (Fin.cast free.symm) (BW.point i) =
      HU.endpoint.inputAt D ((HU.implicit_earlier idx reg ok sc hsc along).trans after)
        (D.anchors.point (time i)))
    (h : SlotsTrack YU BU YW BW (passiveSigma σ q) (Fin.cast free.symm)
      (fun j => Fin.cast hk (R.retention.free (fr j))) (ρ ∘ I.indexAt HW.endpoint start)
      (HU.endpoint.indexAt D ((HU.implicit_earlier idx reg ok sc hsc along).trans after) ∘ time)
      pw budget γs)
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
      SlotsTrack U'.slots U'.anchors W'.slots W'.anchors σ (Fin.cast free.symm)
        (fun j => Fin.cast hk (R.retention.free (fr j))) ((ρ ∘ I.indexAt HW.endpoint start) ∘ sw)
        (U'.indexAt D after ∘ time ∘ sw) pw budget' γs ∧
      SlotSamples σ (Fin.cast free.symm) τB alongW.choose.point
        (fun j => Fin.cast hk (R.retention.free (fr j))) ((ρ ∘ I.indexAt HW.endpoint start) ∘ sw)
        pw budget' (fun i => (U'.slots i).value) (fun i => (W'.slots i).value) ∧
      (∀ᶠ i in atTop, select σ (Fin.cast free.symm) (alongW.choose.point i) =
        U'.inputAt D after (D.anchors.point (time (sw i)))) ∧
      (pw + 3 ≤ budget →
        let step := HW.implicit_earlier (τB ∘ idx) regW okW sw strict alongW
        let width := ρ ∘ I.indexAt HW.endpoint start
        step.Small (width ∘ sw) pw ∧
        ∀ {O : Endpoint source} (dim : I.k = O.k),
          O.StableThrough HW.endpoint (fun j => Fin.cast dim (R.retention.free (fr j))) width pw →
          O.StableThrough W' (fun j => Fin.cast dim (R.retention.free (fr j))) (width ∘ sw) pw) ∧
      (∀ (old : J.Earlier HU.endpoint) (proj : CommonInputs J I 1),
        budget' + pw + 3 ≤ budget →
        InputsNear old start (HU.selectionWithUnknown HW σ count base free) proj
          (fun j => Fin.cast hk (R.retention.free (fr j))) ρ pw budget →
        let p : CommonInputs U' W' R.mode.fresh := ⟨σ, count, base, free⟩
        InputsNear (old.trans (HU.implicit_earlier idx reg ok sc hsc along))
          (start.trans (HW.implicit_earlier (τB ∘ idx) regW okW sw strict alongW)) p proj
          (fun j => Fin.cast hk (R.retention.free (fr j))) ρ pw budget') ∧
      ∀ {E : Endpoint source} (V : Segment X I E), V.retention = R.retention →
        ∀ trial order accuracy, pw ≤ trial → 2 + max (pw + 1) accuracy ≤ budget →
          order + accuracy ≤ budget →
          R.trialAtAnchorSel fr V HU.endpoint HW.endpoint ρ pw order accuracy NU NW idx (τB ∘ idx) ∧
          R.tubeAtAnchorSel fr V HU.endpoint U' HW.endpoint W' ρ pw trial order accuracy NU NW idx (τB ∘ idx) := by
  obtain ⟨regW, okW, sw, strict, alongW, fields, slots, samples, alignment⟩ :=
    HU.slotsTrack_implicit_along HW systems idx reg ok sc hsc along after σ.injective
      (Fin.cast_injective free.symm) hbudget lim unit ht aligned h τB assigned
  have before := HU.implicit_earlier idx reg ok sc hsc along
  let JU := (Stage.solveWithRaws YU BU idx HU.ready reg).get ok
  have graph : ∀ᶠ i in atTop, ∀ j,
      (YU (idx j)).value (select (passiveSigma σ q) (Fin.cast free.symm) (BW.point i)) = 0 := by
    filter_upwards [aligned] with i hi j
    rw [hi, Endpoint.inputAt_trans before after, HU.implicit_inputAt idx reg ok sc hsc along before]
    exact JU.equations_zero (after.inside _ (D.anchors.admissible _)) j
  refine ⟨regW, okW, sw, strict, alongW, slots, samples, alignment, ?_, ?_, ?_⟩
  · intro reserve
    let JW := (Stage.solveWithRaws YW BW (τB ∘ idx) HW.ready regW).get okW
    let keep (j : Fin kF) := Fin.cast hk (R.retention.free (fr j))
    obtain ⟨_, _, _, preW, preU, _⟩ := h
    obtain ⟨_, _, _, postW, postU, _⟩ := slots
    have move := paired_root_move JW JU σ (Fin.cast free.symm) keep BW strict.tendsto_atTop
      (congrFun alongW.choose_spec) (Nat.lt_succ_self pw) (show 2 + (pw + 1) ≤ budget by omega)
      lim unit graph preW preU fields postW postU
    have small := (HW.implicit_small (k₁ := X.k) (τB ∘ idx) regW okW sw strict alongW move).1
    refine ⟨small, ?_⟩
    intro O dim prior
    have e := HW.implicit_earlier (τB ∘ idx) regW okW sw strict alongW
    intro U fromO last dimU
    exact prior.extend_step e (dim.symm.trans hk)
      (HW.implicit_instructions (τB ∘ idx) regW okW sw strict alongW) (by simp) sw
      (HW.implicit_indexAt (τB ∘ idx) regW okW sw strict alongW e) small preW unit
      fromO last dimU
  · intro old proj reserve prior
    obtain ⟨_, _, track, preW, preU, _⟩ := h
    obtain ⟨_, _, _, postW, postU, _⟩ := slots
    exact InputsNear.implicit_step HU HW old start proj idx reg ok sc hsc along (τB ∘ idx)
      regW okW sw strict alongW σ count base free _ lim unit reserve track prior graph
      ⟨preW, preU, fields, postW, postU⟩
  · intro E V hr trial order accuracy le reserve₁ reserve₂
    refine R.tubeAtAnchor_pair_sel V HU HW start idx reg ok sc hsc along (τB ∘ idx) regW okW sw strict alongW
      σ count base free retained hk lim unit le reserve₁ reserve₂ graph ?_
    obtain ⟨_, _, _, preW, preU, _⟩ := h
    obtain ⟨_, _, _, postW, postU, _⟩ := slots
    rw [hr]
    exact ⟨preW, preU, fields, postW, postU⟩

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.replay_solve_with_tube_sel
