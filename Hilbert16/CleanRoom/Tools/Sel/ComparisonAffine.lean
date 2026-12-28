import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Calculus.RetestAffineChoice
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonAffine
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.OrdinaryPull
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.ReplayTrackSteps
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.RetainedSelection
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RoomNear
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.ComparisonMoves
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.Transport
import Hilbert16.Retest.PrefixSupport
/-! # Lifting an affine coordinate change at the selected center, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:254–269,319–332`.  -/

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
  {time : ℕ → ℕ} {ρ : ℕ → ℝ} {pw budget cnt : ℕ} {γ : Fin cnt → Space MU}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 2400000 in

theorem comparedAtSel.affine (calculus : Packages.FormulaPacketClosure source)
    (HU : StageHistory source YU BU) (HW : StageHistory source YW BW)
    (c : Space NU) (A : Space NU ≃L[ℝ] Space NU)
    (ok : ((Move.affine bU c A).calculate YU).isSome)
    (points : RegimeAt (((Move.affine bU c A).slots YU ok) 0).core
      ((Move.affine bU c A).sample KU BU.point))
    {old : J.Earlier HU.endpoint} {new : I.Earlier HW.endpoint} {hk : I.k = KW}
    {after : (HU.move (.affine bU c A) ok points).endpoint.Earlier D}
    {p : CommonInputs HU.endpoint HW.endpoint R.mode.fresh} {proj : CommonInputs J I 1}
    (nonneg : ∀ t, 0 ≤ exponentOfCoordinates MU (γ t))
    (prev : R.comparedAtSel fr new hk old
      ((HU.move_earlier (.affine bU c A) ok points).trans after)
      p proj time ρ pw (budget + 1) γ) :
    ∃ (c' : Space NW) (A' : Space NW ≃L[ℝ] Space NW) (ret : RetainedAffine p.ordinary bU c A bW c' A')
      (YW' : Fin (dW + 1) → RealPacketField TW GW NW c')
      (BW' : PacketRegimeWitness (YW' 0).core) (HW' : StageHistory source YW' BW')
      (S : Segment HW.endpoint HW.endpoint HW'.endpoint),
      (S.retention = Retention.identity HW.endpoint ∧ S.clock = id) ∧ S.changes = [.affine bW c' A'] ∧
      HW.endpoint.indexAt HW'.endpoint S.earlier = id ∧
      HW.endpoint.inputAt HW'.endpoint S.earlier = affinePacketInput KW bW c' A' ∧
      HW.endpoint.AnchorsKept HW'.endpoint S.earlier ∧
      R.comparedAtSel fr (new.trans S.earlier) hk (old.trans (HU.move_earlier (.affine bU c A) ok points))
        after ⟨p.ordinary, p.count, fun i => (ret.1 i).2, p.free⟩ proj time ρ pw budget γ := by
  let M := Move.affine bU c A
  let HU' := HU.move M ok points
  let hU := HU.move_earlier M ok points
  obtain ⟨c', A', ret⟩ := RetainedAffine.exists_extension p.ordinary bU c A bW p.base
  have inv (i : ℕ) : affinePacketInput KU bU c A (points.choose.point i) = BU.point i := by
    rw [points.choose_spec]
    exact Move.input_sample_affine bU c A BU.point i
  have facts := prev
  obtain ⟨_, _, keep, _, _, lim, unit, slots, _⟩ := facts
  let frozen (j : Fin kF) := Fin.cast hk (R.retention.free (fr j))
  obtain ⟨YW', BW', HW', S, _, plain, ch, idx, inp, kept, next⟩ :=
    slotsTrack_affine HU' (calculus.1 HU'.endpoint).1 A
      (fun x => M.room_iff YU ok 0 x)
      (fun i _ hx => (M.actual YU ok i ((HU'.slot_domain i).symm.subset hx)).2)
      (fun x hx => (Stage.scalar_scale (M.slots YU ok 0) x hx).2.symm.trans
        ((((M.calculate YU).get ok).property.2 0).2.2.1 x hx).2)
      inv HW (calculus.1 HW.endpoint).2.1 c' A' p.ordinary.injective
      (Fin.cast_injective p.free.symm) (ret.project_input _)
      (fun j => Fin.cast p.free (frozen j)) frozen (fun _ => Fin.ext rfl)
      lim unit nonneg slots
  refine ⟨c', A', ret, YW', BW', HW', S, plain, ch, idx, inp, kept, ?_⟩
  let q : CommonInputs HU'.endpoint HW'.endpoint R.mode.fresh :=
    ⟨p.ordinary, p.count, fun i => (ret.1 i).2, p.free⟩
  have read : HU.endpoint.inputAt HU'.endpoint hU = affinePacketInput KU bU c A :=
    HU.move_inputAt M ok points hU
  have commute_sel (x) : p.project (HW.endpoint.inputAt HW'.endpoint S.earlier x) =
      HU.endpoint.inputAt HU'.endpoint hU (q.project x) := by
    rw [p.project_eq_select, q.project_eq_select, read, inp]
    exact ret.project_input _ _
  have inj : Function.Injective (HU.endpoint.inputAt HU'.endpoint hU) := by
    rw [read]
    exact RetainedAffine.input_injective _ _ _ _
  have align := comparedAtSel.commute_anchors (after := after) hU S.earlier prev kept q commute_sel inj
  have result := comparedAtSel.commute (after := after) (γ' := γ) hU S.earlier prev kept hk q keep commute_sel align
  rw [idx, Function.comp_id] at result
  apply result
  rw [Endpoint.indexAt_trans hU after, HU.move_indexAt M ok points hU, Function.id_comp] at next
  exact next

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.comparedAtSel.affine
