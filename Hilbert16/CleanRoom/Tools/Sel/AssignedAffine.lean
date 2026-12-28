import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.AssignedAffine
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.OrdinarySteps
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.RetainedSelection
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AssignedAt
import Hilbert16.CleanRoom.Tools.Sel.AssignedCommute
import Hilbert16.CleanRoom.Tools.Sel.ComparisonAffine
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.Transport
import Hilbert16.Retest.PrefixSupport
/-! # The assigned values after an affine change, with a chosen set of frozen inputs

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
  {TU : Type} {MU NU KU dU : ℕ} {GU : FlagSignature MU KU} {bU : Space NU}
  {YU : Fin (dU + 1) → RealPacketField TU GU NU bU} {BU : PacketRegimeWitness (YU 0).core}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {bW : Space NW}
  {YW : Fin (dW + 1) → RealPacketField TW GW NW bW} {BW : PacketRegimeWitness (YW 0).core}
  {time slot : ℕ → ℕ} {pw budget B depth : ℕ}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 2400000 in

theorem assignedAtSel.affine (calculus : Packages.FormulaPacketClosure source)
    (HU : StageHistory source YU BU) (HW : StageHistory source YW BW)
    (c : Space NU) (A : Space NU ≃L[ℝ] Space NU)
    (ok : ((Move.affine bU c A).calculate YU).isSome)
    (points : RegimeAt (((Move.affine bU c A).slots YU ok) 0).core
      ((Move.affine bU c A).sample KU BU.point))
    {old : J.Earlier HU.endpoint} {new : I.Earlier HW.endpoint} {hk : I.k = KW}
    {after : (HU.move (.affine bU c A) ok points).endpoint.Earlier D}
    {p : CommonInputs HU.endpoint HW.endpoint R.mode.fresh} {proj : CommonInputs J I 1}
    (prev : R.assignedAtSel fr new hk old
      ((HU.move_earlier (.affine bU c A) ok points).trans after)
      p proj time slot pw B (budget + 1) depth) :
    ∃ (c' : Space NW) (A' : Space NW ≃L[ℝ] Space NW) (ret : RetainedAffine p.ordinary bU c A bW c' A')
      (YW' : Fin (dW + 1) → RealPacketField TW GW NW c')
      (BW' : PacketRegimeWitness (YW' 0).core) (HW' : StageHistory source YW' BW')
      (S : Segment HW.endpoint HW.endpoint HW'.endpoint),
      (S.retention = Retention.identity HW.endpoint ∧ S.clock = id) ∧ S.changes = [.affine bW c' A'] ∧
      HW.endpoint.indexAt HW'.endpoint S.earlier = id ∧
      HW.endpoint.inputAt HW'.endpoint S.earlier = affinePacketInput KW bW c' A' ∧
      HW.endpoint.AnchorsKept HW'.endpoint S.earlier ∧
      R.assignedAtSel fr (new.trans S.earlier) hk (old.trans (HU.move_earlier (.affine bU c A) ok points))
        after ⟨p.ordinary, p.count, fun i => (ret.1 i).2, p.free⟩ proj time slot pw B budget depth := by
  let M := Move.affine bU c A
  let HU' := HU.move M ok points
  let hU := HU.move_earlier M ok points
  obtain ⟨c', A', ret, YW', BW', HW', S, plain, ch, idx, inp, kept, row⟩ :=
    comparedAtSel.affine (after := after) calculus HU HW c A ok points (γ := Fin.elim0)
      (fun i => i.elim0) prev.row
  refine ⟨c', A', ret, YW', BW', HW', S, plain, ch, idx, inp, kept, ?_⟩
  let q : CommonInputs HU'.endpoint HW'.endpoint R.mode.fresh :=
    ⟨p.ordinary, p.count, fun i => (ret.1 i).2, p.free⟩
  have fixed : S.earlier.fixedFree := by
    refine Endpoint.Earlier.fixedFree.of_plain S.earlier ?_
    have ins : HW'.endpoint.instructions = HW.endpoint.instructions ++ [.affine bW c' A'] := by
      rw [← S.expands, ch]
      rfl
    rw [ins, List.drop_left]
    simp
  have equation := prev.equation.extend_kept S.earlier kept (by
    intro fresh j first
    refine ⟨j, rfl, fun x => ?_⟩
    rw [inp]
    have order : ∀ i, (p.ordinary i).val = 1 + i.val := by
      intro i
      rw [← fresh]
      exact prev.row.2.2.1 i
    exact ret.fixed_first order first x)
  rw [idx, Function.comp_id] at equation
  have commute_sel (x) : p.project (HW.endpoint.inputAt HW'.endpoint S.earlier x) =
      HU.endpoint.inputAt HU'.endpoint hU (q.project x) := by
    rw [p.project_eq_select, q.project_eq_select, HU.move_inputAt M ok points hU, inp]
    exact ret.project_input _ _
  exact assignedAtSel.commute (after := after) calculus hU S.earlier (prev.weaken (Nat.le_succ _))
    rfl rfl fixed kept commute_sel equation row

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.assignedAtSel.affine
