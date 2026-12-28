import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionTools
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RightStore
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # Storing an auxiliary expression on the lifted chart, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `04-calculus.tex:223–241`, `05-elimination.tex:264–281,295–317,425–435`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {cW : Space NW}
  {YW : Fin (dW + 1) → RealPacketField TW GW NW cW} {BW : PacketRegimeWitness (YW 0).core}
  (HW : StageHistory source YW BW)
  (g : PacketFormula (dW + 1) NW MW KW) (admW : Stage.wellFormed YW BW g)
  (okW : (HW.packet g).isSome) (posW : ((HW.packet g).get okW).Positive)
  (canW : Stage.canStore YW BW g okW)
  {old : J.Earlier U} {after : U.Earlier D}
  {new : I.Earlier HW.endpoint} {hk : I.k = KW}
  {p : CommonInputs U HW.endpoint R.mode.fresh}
  {proj : CommonInputs J I 1} {time : ℕ → ℕ} {pw cnt budget : ℕ} {γ : Fin cnt → Space U.m}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 2300000 in

theorem LiftRequest.comparedAtSel.right_store {ρ : ℕ → ℝ}
    (prev : R.comparedAtSel fr new hk old after p proj time ρ pw budget γ) :
    let S := HW.storeSegment g admW okW posW canW
    R.comparedAtSel fr (new.trans S.earlier) hk old after ⟨p.ordinary, p.count, p.base, p.free⟩ proj
      (time ∘ HW.endpoint.indexAt (HW.absorb g admW okW posW canW).endpoint S.earlier)
      ρ pw budget γ := by
  obtain ⟨strict, idx, hp, lower, aligned, lim, units, slots, inputs⟩ := prev
  let S := HW.storeSegment g admW okW posW canW
  let W' := (HW.absorb g admW okW posW canW).endpoint
  let sw := HW.endpoint.indexAt W' S.earlier
  have clock := HW.absorb_indexAt g admW okW posW canW S.earlier
  have hs : StrictMono sw := Endpoint.indexAt_strictMono S.earlier
  have tend := hs.tendsto_atTop
  have reindex : ρ ∘ I.indexAt W' (new.trans S.earlier) =
      (ρ ∘ I.indexAt HW.endpoint new) ∘ sw := by
    rw [Endpoint.indexAt_trans new S.earlier]
    rfl
  refine ⟨strict.comp hs, ?_, hp, lower, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [Endpoint.indexAt_trans new S.earlier, Function.comp_apply, idx]
    rfl
  · filter_upwards [tend.eventually aligned] with i hi
    have atAnchor : W'.anchors.point i = HW.endpoint.anchors.point (sw i) := by
      unfold sw
      rw [clock]
      rfl
    rw [atAnchor]
    exact hi
  · rw [reindex]
    exact lim.comp tend
  · rw [reindex]
    exact tend.eventually units
  · rw [reindex, show sw = _ from clock, clock]
    exact HW.slotsTrack_right (U := U) g admW okW posW canW _ units _ slots
  · intro o acc fit j
    have cmp := (inputs o acc fit j).reindex tend
    rw [Endpoint.inputAt_trans new S.earlier, HW.absorb_inputAt g admW okW posW canW S.earlier,
      Endpoint.indexAt_trans new S.earlier]
    rw [show sw = _ from clock] at cmp
    rw [clock]
    exact cmp

end Hilbert16.CleanRoom

#print axioms Hilbert16.CleanRoom.LiftRequest.comparedAtSel.right_store
