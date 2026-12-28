import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FillHit
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftOpenPromotion
import Hilbert16.CleanRoom.LiftPlaced
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PlaceSelected
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.ThicknessResponse
import Hilbert16.Retest.PrefixSupport
/-! # Placement at the center hit after promotion

Move the independent inputs to the transported center hit.
All these inputs are common, since the distinguished residual
already belongs to the center chart. The placement preserves the
signed transverse equation and the stored reverse polynomials.
Source: `05-elimination.tex:233–245,254–281,354–372,387–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)

set_option maxHeartbeats 1500000 in
theorem promotion_placed (calculus : Packages.FormulaPacketClosure source)
    {d l : ℕ} {a : Space l} {q : Promotion l I.m I.k} {ξ : Fin e}
    (mode : R.mode = .promotion d a q ξ) (depth : ℕ) {cnt : ℕ} (γ : Fin cnt → Space I.m)
    (nonneg : ∀ i, 0 ≤ exponentOfCoordinates I.m (γ i)) {powers : Powers} {order : ℕ}
    (moderate : R.Moderate powers order) :
    ∃ (TW : Type) (mW kW nW dW : ℕ) (FW : FlagSignature mW kW) (bW : Space nW)
      (YW : Fin (dW + 1) → RealPacketField TW FW nW bW) (BW : PacketRegimeWitness (YW 0).core)
      (HW : StageHistory source YW BW) (V : Segment X I HW.endpoint) (time : ℕ → ℕ)
      (extra : List (Change I.m I.k)) (p : CommonInputs J HW.endpoint R.mode.fresh)
      (proj : CommonInputs J I 1),
      V.retention = R.retention ∧ V.clock = R.clock ∧ R.mode.reorder [] ∧ V.StoredStart ∧
      extra.length = cnt + I.n ∧
      (∀ c ∈ extra, c.Auxiliary) ∧
      V.changes = reverseBlock J.n (I.d + 1) I.m I.k depth ++ extra ++ [.select] ++
        [R.mode.withStored (I.d + 1 + (cnt + I.n))] ++ [.select, .adjust] ∧
      (∀ j c, V.changes[j]? = some c → V.validChange j c) ∧
      StrictMono time ∧ (∀ t, I.indexAt HW.endpoint V.earlier t = R.referenceIndex (time t)) ∧
      p.retains ∧ (∀ i, (proj.ordinary i).val = i.val) ∧
      (∀ x, proj.project (I.inputAt HW.endpoint V.earlier x) = p.project x) ∧
      (∃ w : Fin I.n, w.val = J.n ∧ V.earlier.ReverseList w depth γ) ∧
      (∀ x ∈ HW.endpoint.field.core.realDomain, V.atStart x R.augmented.transverseIndex =
        R.widthPower (V.atStart x) * lateralSign q.sign) ∧
      (∀ i, p.project (BW.point i) = R.hit (time i)) ∧
      ∀ pw, powers.availableSource ≤ pw →
        RoomIn BW.point (R.ambientReferenceTransverse ∘ I.indexAt HW.endpoint V.earlier) pw
          (frozenSlice V.oldFree BW.point) (YW 0).core.realDomain ∧
        RoomIn BW.point (R.ambientReferenceTransverse ∘ I.indexAt HW.endpoint V.earlier) pw
          (frozenSlice V.oldFree BW.point) (p.project ⁻¹' J.field.core.realDomain) := by
  obtain ⟨TW, mW, kW, nW, dW, FW, bW, YW, BW, HW, V, time, extra, p, proj, retain,
    clock, reorder, stored, len, stores, changes, valid, strict, idx, hp, lower, inp,
    ⟨w, hw, rev⟩, equation, aligned⟩ := R.lift_open_promotion calculus mode depth γ nonneg
  have kept := V.keeps_opening (J := J) R.mode depth (I.d + 1) (I.d + 1 + (cnt + I.n)) extra []
    (fun c hc => (stores c hc).isStore) reorder changes
  let frozen (j : Fin Y.k) := V.oldFree (Fin.cast R.center.2.1.symm j)
  have same (j : Fin Y.k) : (frozen j).val = (C.retention.free j).val := by
    simp only [frozen, Segment.oldFree, Fin.val_cast, retain]
    exact R.free_inputs j
  obtain ⟨s, B', H', S, hs, _, ch, idxS, inpS, _, points, rooms⟩ :=
    p.place_selected L moderate.1.1 moderate.2.1 (R.reference_scale calculus).1
      R.augmented.2.2.2.1 V.earlier kept time strict.tendsto_atTop aligned frozen same
  let p' : CommonInputs J H'.endpoint R.mode.fresh := ⟨p.ordinary, p.count, p.base, p.free⟩
  have index : I.indexAt H'.endpoint (V.extend S).earlier = R.referenceIndex ∘ time ∘ s := by
    rw [Endpoint.indexAt_trans V.earlier S.earlier, idxS, show
      I.indexAt HW.endpoint V.earlier = R.referenceIndex ∘ time from funext idx]
    rfl
  refine ⟨HW.endpoint.Tag, HW.endpoint.m, HW.endpoint.k, HW.endpoint.n, HW.endpoint.d,
    HW.endpoint.F, HW.endpoint.b, HW.endpoint.slots, B', H', V.extend S, time ∘ s, extra, p', proj,
    retain, clock, reorder, stored.extend S, len, stores, ?_, ?_, strict.comp hs, congrFun index,
    hp, lower, ?_, ⟨w, hw, rev.extend S.earlier⟩, ?_, points, ?_⟩
  · rw [Segment.extend_changes, changes, ch, Change.cast_select_adjust]
  · refine V.extend_valid S valid fun i c hc => ?_
    have mem := List.mem_of_getElem? hc
    rw [ch] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> trivial
  · intro x
    rw [Endpoint.inputAt_trans V.earlier S.earlier, inpS]
    exact inp x
  · intro x hx
    rw [Segment.atStart, Endpoint.inputAt_trans V.earlier S.earlier, inpS]
    exact equation x hx
  · intro pw hpw
    have result := rooms pw hpw
    have slice : frozenSlice frozen B'.point = frozenSlice V.oldFree B'.point :=
      frozenSlice_cast B'.point V.oldFree R.center.2.1.symm
    rw [slice] at result
    rw [R.selected_scale (V.extend S).earlier (time := time ∘ s) (congrFun index)]
    exact result

#print axioms promotion_placed

end Hilbert16.CleanRoom.LiftRequest
