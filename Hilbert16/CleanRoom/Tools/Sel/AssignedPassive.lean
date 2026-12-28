import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.AssignedPassive
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.GraphSelection
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.OrdinarySteps
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AssignedAt
import Hilbert16.CleanRoom.Tools.Sel.AssignedCommute
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.ComparisonPassive
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.Transport
import Hilbert16.Retest.PrefixSupport
/-! # The assigned values after inserting independent unknowns, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:254–281,319–332,439–493`.  -/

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
  {TU : Type} {MU NU KU dU q : ℕ} {GU : FlagSignature MU KU} {bU : Space NU}
  {YU : Fin (dU + 1) → RealPacketField TU GU NU bU} {BU : PacketRegimeWitness (YU 0).core}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {bW : Space NW}
  {YW : Fin (dW + 1) → RealPacketField TW GW NW bW} {BW : PacketRegimeWitness (YW 0).core}
  {time slot : ℕ → ℕ} {pw budget B depth : ℕ}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 2400000 in

theorem assignedAtSel.passive (calculus : Packages.FormulaPacketClosure source)
    (HU : StageHistory source YU BU) (HW : StageHistory source YW BW)
    (v : Space q) (u : ℕ → Space q) (hu : Tendsto u atTop (𝓝 v))
    (ok : ((Move.passive bU v u hu).calculate YU).isSome)
    (points : RegimeAt (((Move.passive bU v u hu).slots YU ok) 0).core
      ((Move.passive bU v u hu).sample KU BU.point))
    {old : J.Earlier HU.endpoint} {new : I.Earlier HW.endpoint} {hk : I.k = KW}
    {after : (HU.move (.passive bU v u hu) ok points).endpoint.Earlier D}
    {p : CommonInputs HU.endpoint HW.endpoint R.mode.fresh} {proj : CommonInputs J I 1}
    (prev : R.assignedAtSel fr new hk old
      ((HU.move_earlier (.passive bU v u hu) ok points).trans after)
      p proj time slot pw B (budget + 1) depth) :
    ∃ (YW' : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW v))
      (BW' : PacketRegimeWitness (YW' 0).core) (HW' : StageHistory source YW' BW')
      (hW : HW.endpoint.Earlier HW'.endpoint),
      let HU' := HU.move (.passive bU v u hu) ok points
      let hU := HU.move_earlier (.passive bU v u hu) ok points
      HW'.endpoint.instructions = HW.endpoint.instructions ++ [.passive v] ∧
      HW.endpoint.indexAt HW'.endpoint hW = id ∧
      HW.endpoint.inputAt HW'.endpoint hW =
        (passiveInputProjection NW q KW : Space ((NW + q) + KW) → Space (NW + KW)) ∧
      HW.endpoint.AnchorsKept HW'.endpoint hW ∧
      R.assignedAtSel fr (new.trans hW) hk (old.trans hU) after
        (HU'.selectionWithUnknown HW' p.ordinary p.count p.base p.free) proj time slot pw B budget depth := by
  let M := Move.passive bU v u hu
  let HU' := HU.move M ok points
  let hU := HU.move_earlier M ok points
  obtain ⟨YW', BW', HW', hW, instruction, idx, inp, kept, row⟩ :=
    comparedAtSel.passive (after := after) calculus HU HW v u hu ok points (γ := Fin.elim0)
      (fun i => i.elim0) prev.row
  refine ⟨YW', BW', HW', hW, instruction, idx, inp, kept, ?_⟩
  let q' := HU'.selectionWithUnknown HW' p.ordinary p.count p.base p.free
  have fixed : hW.fixedFree := by
    refine Endpoint.Earlier.fixedFree.of_plain hW ?_
    rw [instruction, List.drop_left]
    simp
  have equation := prev.equation.extend_kept hW kept (by
    intro _ j _
    refine ⟨j.castAdd q, rfl, fun x => ?_⟩
    rw [inp]
    change Fin NW at j
    change Space ((NW + q) + KW) at x
    change passiveInputProjection NW q KW x (Fin.castAdd KW j) =
      x (Fin.castAdd KW (Fin.castAdd q j))
    simp only [passiveInputProjection, coordinateSelector_apply, passiveInputIndex, Fin.addCases_left])
  rw [idx, Function.comp_id] at equation
  have commute_sel (x) : p.project (HW.endpoint.inputAt HW'.endpoint hW x) =
      HU.endpoint.inputAt HU'.endpoint hU (q'.project x) := by
    rw [p.project_eq_select, q'.project_eq_select, HU.move_inputAt M ok points hU, inp]
    exact select_passiveProjection _ _ _
  exact assignedAtSel.commute (after := after) calculus hU hW (prev.weaken (Nat.le_succ _)) rfl
    rfl fixed kept commute_sel equation row

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.assignedAtSel.passive
