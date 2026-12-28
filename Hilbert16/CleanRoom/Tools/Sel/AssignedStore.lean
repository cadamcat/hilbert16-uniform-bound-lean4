import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.AssignedStore
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.ComparedAppend
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.DivisorProduct
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.GeneratedSteps
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.ReverseExponents
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StoredReverse
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AssignedAppend
import Hilbert16.CleanRoom.Tools.Sel.AssignedAt
import Hilbert16.CleanRoom.Tools.Sel.AssignedSlots
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.Sel.ComparedAppend
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.InteriorPowers
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # The next assigned store on the lifted chart, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–332,439–493`.  -/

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
  {depth : ℕ}

set_option maxHeartbeats 2600000 in

theorem assignedAtSel.append (calculus : Packages.FormulaPacketClosure source)
    (le : small ≤ budget)
    (prev : R.assignedAtSel fr new hk old ((HU.storeSegment f adm ok pos can).earlier.trans after)
      p proj time slot pw B budget depth)
    (strict : StrictMono τ) (kept : ∀ i ≤ dU, τ i = slot i) (next : τ (dU + 1) = dW + 1)
    (charged : R.coveredFormula g)
    (values_sel : R.pairedValuesSel fr new hk p pw B small (HU.value f) (HW.value g)) :
    let S := HW.storeSegment g admW okW posW canW
    R.assignedAtSel fr (new.trans S.earlier) hk (old.trans (HU.storeSegment f adm ok pos can).earlier)
      after ⟨p.ordinary, p.count, p.base, p.free⟩ proj
      (time ∘ HW.endpoint.indexAt (HW.absorb g admW okW posW canW).endpoint S.earlier)
      τ pw B small depth := by
  let S := HW.storeSegment g admW okW posW canW
  have work := comparedAtSel.append HU HW f adm ok pos can g admW okW posW canW
    (after := after) calculus le prev.row values_sel
  have anchors := HW.absorb_anchorsKept g admW okW posW canW S.earlier
  have equation := prev.equation.extend_kept S.earlier anchors (by
    intro _ j _
    refine ⟨j, rfl, fun x => ?_⟩
    rw [HW.absorb_inputAt g admW okW posW canW S.earlier]
    rfl)
  exact ⟨prev.power, le.trans prev.reserve, strict, work, prev.inside.extend anchors work,
    equation, prev.stored.extend S.earlier, prev.inverse.extend S.earlier,
    ordinaryBudget.append HU HW f adm ok pos can g admW okW posW canW le prev.ordinary,
    prev.generated.append new (HW.absorb_instructions g admW okW posW canW)
      (fun i hi => by obtain rfl := List.mem_singleton.mp hi; exact charged),
    assignedSlotsSel.append HU HW f adm ok pos can g admW okW posW canW calculus
      old.d_le le prev.assigned kept next values_sel equation (work.test_inputs prev.power)⟩

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.assignedAtSel.append
