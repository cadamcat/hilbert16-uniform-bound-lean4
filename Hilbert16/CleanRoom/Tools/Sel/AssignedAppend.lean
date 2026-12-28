import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AssignedAppend
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinarySteps
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionTools
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarEstimate
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StoreStep
import Hilbert16.CleanRoom.StoreTransport
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AssignedSlots
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.Sel.ComparedAppend
import Hilbert16.CleanRoom.Tools.Sel.EqualNew
import Hilbert16.CleanRoom.Tools.Sel.EstimateEquality
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # The assigned values after a matched pair of stores, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–281,319–332,439–493`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

variable {TU : Type} {MU NU KU dU : ℕ} {GU : FlagSignature MU KU} {cU : Space NU}
  {YU : Fin (dU + 1) → RealPacketField TU GU NU cU} {BU : PacketRegimeWitness (YU 0).core}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {cW : Space NW}
  {YW : Fin (dW + 1) → RealPacketField TW GW NW cW} {BW : PacketRegimeWitness (YW 0).core}
  (HU : StageHistory source YU BU) (HW : StageHistory source YW BW)
  (f : PacketFormula (dU + 1) NU MU KU)
  (adm : Stage.wellFormed YU BU f) (ok : (HU.packet f).isSome)
  (pos : ((HU.packet f).get ok).Positive) (can : Stage.canStore YU BU f ok)
  (g : PacketFormula (dW + 1) NW MW KW) (admW : Stage.wellFormed YW BW g)
  (okW : (HW.packet g).isSome) (posW : ((HW.packet g).get okW).Positive)
  (canW : Stage.canStore YW BW g okW)
  {old : J.Earlier HU.endpoint} {after : (HU.absorb f adm ok pos can).endpoint.Earlier D}
  {new : I.Earlier HW.endpoint} {hk : I.k = KW}
  {p : CommonInputs HU.endpoint HW.endpoint R.mode.fresh}
  {proj : CommonInputs J I 1} {time : ℕ → ℕ} {pw cnt budget small B : ℕ} {γ : Fin cnt → Space MU}
  {slot τ : ℕ → ℕ}

theorem pairedValuesSel.append {u : Space (NU + KU) → ℝ} {v : Space (NW + KW) → ℝ}
    (prev : R.pairedValuesSel fr new hk p pw B budget u v) (le : small ≤ budget) :
    let S := HW.storeSegment g admW okW posW canW
    R.pairedValuesSel fr (U := (HU.absorb f adm ok pos can).endpoint) (new.trans S.earlier) hk
      ⟨p.ordinary, p.count, p.base, p.free⟩ pw B small u v := by
  let S := HW.storeSegment g admW okW posW canW
  have fixed : S.earlier.fixedFree := by
    refine Endpoint.Earlier.fixedFree.of_plain S.earlier ?_
    rw [HW.absorb_instructions g admW okW posW canW, List.drop_left]
    simp
  intro _ o a bound
  have both := prev o a (bound.trans le)
  constructor
  · have reindex := (Endpoint.indexAt_strictMono S.earlier).tendsto_atTop
    rw [HW.absorb_indexAt g admW okW posW canW S.earlier] at reindex
    rw [Endpoint.indexAt_trans new S.earlier, HW.absorb_indexAt g admW okW posW canW S.earlier]
    exact ⟨both.1.1.reindex reindex, both.1.2.reindex reindex⟩
  · intro Z tail kept
    have result := both.2 Z (S.earlier.trans tail) (fixed.trans kept)
    rw [Endpoint.inputAt_trans S.earlier tail, HW.absorb_inputAt g admW okW posW canW S.earlier] at result
    exact result

set_option maxHeartbeats 2600000 in

theorem assignedSlotsSel.append (calculus : Packages.FormulaPacketClosure source)
    (hd : J.d ≤ dU) (le : small ≤ budget)
    (prev : R.assignedSlotsSel fr new hk p slot pw B budget)
    (kept : ∀ i ≤ dU, τ i = slot i) (next : τ (dU + 1) = dW + 1)
    (values_sel : R.pairedValuesSel fr new hk p pw B small (HU.value f) (HW.value g))
    (equation : R.openingEquation (new.trans (HW.storeSegment g admW okW posW canW).earlier) time)
    (test : R.testInputsSel fr (U := (HU.absorb f adm ok pos can).endpoint)
      (new.trans (HW.storeSegment g admW okW posW canW).earlier) hk
      ⟨p.ordinary, p.count, p.base, p.free⟩ pw) :
    R.assignedSlotsSel fr (U := (HU.absorb f adm ok pos can).endpoint)
      (new.trans (HW.storeSegment g admW okW posW canW).earlier) hk
      ⟨p.ordinary, p.count, p.base, p.free⟩ τ pw B small := by
  refine ⟨fun i hi => (kept i (hi.trans hd)).trans (prev.1 i hi), ?_⟩
  intro i
  change Fin (dU + 1 + 1) at i
  induction i using Fin.lastCases with
  | last =>
    intro _
    refine ⟨Fin.last (dW + 1), next, ?_⟩
    intro o a bound
    have row := pairedValuesSel.append HU HW f adm ok pos can g admW okW posW canW
      values_sel le_rfl o a bound
    have oldEq : EqOn (HU.value f) (Stage.store YU BU f ok can (Fin.last (dU + 1))).value
        (Stage.store YU BU f ok can 0).core.realDomain :=
      fun x hx => (HU.store_last_value f adm ok pos can x hx).symm
    have newEq : EqOn (HW.value g) (Stage.store YW BW g okW canW (Fin.last (dW + 1))).value
        (Stage.store YW BW g okW canW 0).core.realDomain :=
      fun x hx => (HW.store_last_value g admW okW posW canW x hx).symm
    exact (row.congr_old calculus equation test oldEq).congr_new calculus equation test newEq
  | cast l =>
    intro later
    obtain ⟨j, same, readings⟩ := prev.2 l later
    refine ⟨j.castSucc, (kept l.val (Nat.le_of_lt_succ l.isLt)).trans same, ?_⟩
    erw [Stage.store_value_castSucc YU BU f ok can l, Stage.store_value_castSucc YW BW g okW canW j]
    exact pairedValuesSel.append HU HW f adm ok pos can g admW okW posW canW readings le

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.pairedValuesSel.append
#print axioms Hilbert16.CleanRoom.LiftRequest.assignedSlotsSel.append
