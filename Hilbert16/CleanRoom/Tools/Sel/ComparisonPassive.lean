import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonPassive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.GraphSelection
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.OrdinaryPull
import Hilbert16.CleanRoom.PassiveHit
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.ReplayTrackSteps
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RoomNear
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SolveAnchor
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.CompareAdmit
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.ComparisonMoves
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.TrialGeometry
import Hilbert16.CleanRoom.Tools.Sel.TrialToTube
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.Transport
import Hilbert16.Retest.PrefixSupport
/-! # The common comparison when inserting trial variables, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:254–269,319–332,425–435,528–573`.  -/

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
  {time : ℕ → ℕ} {ρ : ℕ → ℝ} {pw budget cnt : ℕ} {γ : Fin cnt → Space MU}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 2400000 in

theorem comparedAtSel.passive (calculus : Packages.FormulaPacketClosure source)
    (HU : StageHistory source YU BU) (HW : StageHistory source YW BW)
    (v : Space q) (u : ℕ → Space q) (hu : Tendsto u atTop (𝓝 v))
    (ok : ((Move.passive bU v u hu).calculate YU).isSome)
    (points : RegimeAt (((Move.passive bU v u hu).slots YU ok) 0).core
      ((Move.passive bU v u hu).sample KU BU.point))
    {old : J.Earlier HU.endpoint} {new : I.Earlier HW.endpoint} {hk : I.k = KW}
    {after : (HU.move (.passive bU v u hu) ok points).endpoint.Earlier D}
    {p : CommonInputs HU.endpoint HW.endpoint R.mode.fresh} {proj : CommonInputs J I 1}
    (nonneg : ∀ t, 0 ≤ exponentOfCoordinates MU (γ t))
    (prev : R.comparedAtSel fr new hk old
      ((HU.move_earlier (.passive bU v u hu) ok points).trans after)
      p proj time ρ pw (budget + 1) γ) :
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
      R.comparedAtSel fr (new.trans hW) hk (old.trans hU) after
        (HU'.selectionWithUnknown HW' p.ordinary p.count p.base p.free) proj time ρ pw budget γ := by
  let M := Move.passive bU v u hu
  let HU' := HU.move M ok points
  let hU := HU.move_earlier M ok points
  let z := HU'.endpoint.inputAt D after ∘ D.anchors.point
  let values_sel := Stage.graphState (n := NU) (q := q) (k := KU) ∘ z ∘ time
  have facts := prev
  obtain ⟨strict, _, keep, _, aligned, lim, unit, slots, _⟩ := facts
  have tr : Tracks HU'.endpoint.anchors.point (Fin.append bU v) z (HU'.endpoint.indexAt D after) :=
    after.tracks_anchors
  have converges : Tendsto values_sel atTop (𝓝 v) := tr.graphState.comp strict.tendsto_atTop
  let frozen (j : Fin kF) := Fin.cast hk (R.retention.free (fr j))
  obtain ⟨YW', BW', HW', hW, instruction, idx, inp, anchors, next⟩ :=
    slotsTrack_passive HU' (calculus.1 HU'.endpoint).1
      (fun x => M.room_iff YU ok 0 x)
      (fun i _ hx => (M.actual YU ok i ((HU'.slot_domain i).symm.subset hx)).2)
      (fun x hx => (Stage.scalar_scale (M.slots YU ok 0) x hx).2.symm.trans
        ((((M.calculate YU).get ok).property.2 0).2.2.1 x hx).2)
      u (congrFun points.choose_spec) HW (calculus.1 HW.endpoint).2.1 values_sel converges
      p.ordinary.injective (Fin.cast_injective p.free.symm)
      (fun j => Fin.cast p.free (frozen j)) frozen (fun _ => Fin.ext rfl)
      lim unit nonneg slots
  have kept : HW.endpoint.AnchorsKept HW'.endpoint hW := by
    refine Eventually.of_forall fun i => ?_
    rw [idx, inp]
    change passiveInputProjection NW q KW (BW'.point i) = BW.point i
    rw [anchors, passiveInputProjection_insert]
  refine ⟨YW', BW', HW', hW, instruction, idx, inp, kept, ?_⟩
  let q' := HU'.selectionWithUnknown HW' p.ordinary p.count p.base p.free
  have oldMap : HU.endpoint.inputAt HU'.endpoint hU =
      (passiveInputProjection NU q KU : Space ((NU + q) + KU) → Space (NU + KU)) :=
    HU.move_inputAt M ok points hU
  have before : p.project = ⇑(select p.ordinary (Fin.cast p.free.symm)) :=
    funext p.project_eq_select
  have projected : q'.project = ⇑(select (passiveSigma p.ordinary q) (Fin.cast p.free.symm)) :=
    funext q'.project_eq_select
  have result := comparedAtSel.commute (after := after) (γ' := γ) hU hW prev kept hk q'
    (HU'.selectionWithUnknown_retains HW' p.ordinary p.count p.base p.free keep)
  rw [idx, Function.comp_id] at result
  refine result ?_ ?_ ?_
  · intro x
    rw [projected, before, oldMap, inp]
    exact select_passiveProjection _ _ _
  · rw [Endpoint.inputAt_trans hU after, oldMap, before] at aligned
    filter_upwards [aligned] with i hi
    rw [projected]
    change select (passiveSigma p.ordinary q) (Fin.cast p.free.symm) (BW'.point i) = z (time i)
    rw [anchors]
    exact select_insert_graphState _ _ _ _ hi
  · rw [Endpoint.indexAt_trans hU after, HU.move_indexAt M ok points hU, Function.id_comp] at next
    exact next

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.comparedAtSel.passive
