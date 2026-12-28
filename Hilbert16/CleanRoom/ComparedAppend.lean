import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AssignedSlots
import Hilbert16.CleanRoom.BothEstimates
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonInterior
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinarySteps
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionTools
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarEstimate
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SlotsAppend
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.StoreSegment
/-! # The pair of positions after a computed store

Take the tail in each of the two actual domains. The
shift of the old indices is absorbed in the map to the
terminal center. The new shift reindexes the selected
positions. On all ordinary variations the two input
maps stay unchanged.
Source: `05-elimination.tex:264–281,319–332,425–435`. -/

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

set_option maxHeartbeats 2400000 in
theorem comparedAt.append (calculus : Packages.FormulaPacketClosure source)
    (le : small ≤ budget)
    (prev : R.comparedAt new hk old ((HU.storeSegment f adm ok pos can).earlier.trans after)
      p proj time R.ambientReferenceTransverse pw budget γ)
    (values : R.pairedValues new hk p pw B small (HU.value f) (HW.value g)) :
    let S := HW.storeSegment g admW okW posW canW
    R.comparedAt (new.trans S.earlier) hk (old.trans (HU.storeSegment f adm ok pos can).earlier) after
      ⟨p.ordinary, p.count, p.base, p.free⟩ proj
      (time ∘ HW.endpoint.indexAt (HW.absorb g admW okW posW canW).endpoint S.earlier)
      R.ambientReferenceTransverse pw small γ := by
  obtain ⟨strict, idx, hp, lower, aligned, lim, unit, slots, inputs⟩ := prev
  let before := (HU.storeSegment f adm ok pos can).earlier
  let U' := (HU.absorb f adm ok pos can).endpoint
  let a := (Stage.store_tail YU BU f ok HU.ready can).choose
  let σ := HU.endpoint.indexAt D (before.trans after) ∘ time
  let fixed (j : Fin X.k) := Fin.cast hk (R.retention.free j)
  let free (j : Fin X.k) := Fin.cast p.free (fixed j)
  have result := HU.slotsTrack_append HW (calculus.1 HU.endpoint).1
    p.ordinary.injective (Fin.cast_injective p.free.symm) free fixed (fun _ => Fin.ext rfl)
    unit σ γ f adm ok pos can g admW okW posW canW le slots (by
      intro o a bound
      have value := (values o a bound).1
      unfold CommonInputs.scalarEstimate at value
      rw [show p.project = ⇑(select p.ordinary (Fin.cast p.free.symm)) from
        funext p.project_eq_select] at value
      exact value)
  let S := HW.storeSegment g admW okW posW canW
  let W' := (HW.absorb g admW okW posW canW).endpoint
  let sw := HW.endpoint.indexAt W' S.earlier
  have clockW := HW.absorb_indexAt g admW okW posW canW S.earlier
  have clockU := HU.absorb_indexAt f adm ok pos can before
  have factor : (fun i => σ (sw i) - a) = U'.indexAt D after ∘ time ∘ sw := by
    funext i
    unfold σ
    rw [Endpoint.indexAt_trans before after, clockU]
    exact Nat.add_sub_cancel _ _
  have reindex : R.ambientReferenceTransverse ∘ I.indexAt W' (new.trans S.earlier) =
      (R.ambientReferenceTransverse ∘ I.indexAt HW.endpoint new) ∘ sw := by
    rw [Endpoint.indexAt_trans new S.earlier]
    rfl
  have hs : StrictMono sw := Endpoint.indexAt_strictMono S.earlier
  have tend := hs.tendsto_atTop
  refine ⟨strict.comp hs, ?_, hp, lower, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [Endpoint.indexAt_trans new S.earlier, Function.comp_apply, idx]
    rfl
  · have read := HU.absorb_inputAt f adm ok pos can before
    rw [Endpoint.inputAt_trans before after, read] at aligned
    filter_upwards [tend.eventually aligned] with i hi
    have atAnchor : W'.anchors.point i = HW.endpoint.anchors.point (sw i) := by
      unfold sw
      rw [clockW]
      rfl
    rw [atAnchor]
    exact hi
  · rw [reindex]
    exact lim.comp tend
  · rw [reindex]
    exact tend.eventually unit
  · rw [reindex, ← factor]
    rw [show sw = _ from clockW]
    exact result
  · intro o acc h j
    have fit := (inputs o acc (h.trans le) j).reindex tend
    rw [Endpoint.inputAt_trans old before, HU.absorb_inputAt f adm ok pos can before,
      Endpoint.inputAt_trans new S.earlier, HW.absorb_inputAt g admW okW posW canW S.earlier,
      Endpoint.indexAt_trans new S.earlier]
    rw [show sw = _ from clockW] at fit
    rw [clockW]
    exact fit

theorem ordinaryBudget.append (le : small ≤ budget)
    (prev : R.ordinaryBudget new old p proj B budget) :
    let S := HW.storeSegment g admW okW posW canW
    R.ordinaryBudget (new.trans S.earlier) (old.trans (HU.storeSegment f adm ok pos can).earlier)
      ⟨p.ordinary, p.count, p.base, p.free⟩ proj B small := by
  let S := HW.storeSegment g admW okW posW canW
  let before := (HU.storeSegment f adm ok pos can).earlier
  have fixed : S.earlier.fixedFree := by
    refine Endpoint.Earlier.fixedFree.of_plain S.earlier ?_
    rw [HW.absorb_instructions g admW okW posW canW, List.drop_left]
    simp
  intro _ o a bound Z tail free j
  have prevStep := prev o a (bound.trans le) Z (S.earlier.trans tail) (fixed.trans free) j
  rw [Endpoint.inputAt_trans S.earlier tail, HW.absorb_inputAt g admW okW posW canW S.earlier] at prevStep
  rw [Endpoint.inputAt_trans old before, HU.absorb_inputAt f adm ok pos can before,
    Endpoint.inputAt_trans new S.earlier, HW.absorb_inputAt g admW okW posW canW S.earlier]
  exact prevStep

#print axioms comparedAt.append
#print axioms ordinaryBudget.append

end Hilbert16.CleanRoom.LiftRequest
