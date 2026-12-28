import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonOpening
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.GeneratedSteps
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningReadings
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.QuietEnd
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoredReverse
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.ThicknessEquation
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.RoomAcrossLift
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.ComparedReadings
import Hilbert16.CleanRoom.Tools.Sel.ComparisonOpening
import Hilbert16.CleanRoom.Tools.Sel.ComparisonRow
import Hilbert16.CleanRoom.Tools.Sel.PairedPrefix
import Hilbert16.CleanRoom.Tools.Sel.StartSlices
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.Retest.PrefixSupport
/-! # The initial comparison on a room with exact retained readings, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:233–245,254–269,345–352,383–400,425–435`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy budget pw cnt : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 1500000 in

theorem opening_with_readings_sel (calculus : Packages.FormulaPacketClosure source)
    {d l : ℕ} {u : Space 1} {a : Space l} {t : ThicknessFloor d l I.m I.k}
    (mode : R.mode = .thickness a u t) {powers : Powers}
    (moderate : R.Moderate powers order) [R.LowerRoomAcross fr R.referenceTransverse powers.availableSource] [startSlices : R.StartSlices]
    (γ : Fin cnt → Space J.m) (nonneg : ∀ i, 0 ≤ exponentOfCoordinates J.m (γ i))
    (budget accuracy pw : ℕ) (large : powers.availableSource ≤ pw) (one : 1 ≤ pw) :
    ∃ (TW : Type) (mW kW nW dW : ℕ) (FW : FlagSignature mW kW) (bW : Space nW)
      (YW : Fin (dW + 1) → RealPacketField TW FW nW bW) (BW : PacketRegimeWitness (YW 0).core)
      (H : StageHistory source YW BW) (V : Segment X I H.endpoint) (time : ℕ → ℕ)
      (p : CommonInputs J H.endpoint R.mode.fresh) (proj : CommonInputs J I 1)
      (fresh : Fin H.endpoint.n),
      V.retention = R.retention ∧ V.clock = R.clock ∧
      V.InitialReadings ∧ V.StoredStart ∧ (∀ i c, V.changes[i]? = some c → V.validChange i c) ∧
      R.orderedThrough V 0 ∧ R.generated H.endpoint ∧ V.quietEnd ∧
      R.pairedThroughSel fr V H.endpoint R.ambientReferenceTransverse pw order accuracy 0 ∧
      R.ThicknessEquation V.earlier (u 0) time fresh ∧
      H.endpoint.StableThrough H.endpoint (fun j => V.oldFree (fr j)) (V.hitScale R.ambientReferenceTransverse) pw ∧
      R.storedReverse V.earlier (2 * budget + 2) γ ∧
      (∀ x, proj.project (V.atStart x) = p.project x) ∧ V.ReadsRoom ∧ H.chain.cutsKeepSlices ∧
      R.comparedSel fr V (Or.inl rfl : J.Earlier J) C.earlier p proj time
        R.ambientReferenceTransverse pw budget γ := by
  obtain ⟨TW, mW, kW, nW, dW, FW, bW, YW, BW, H, V, time, p, proj, fresh, retain,
    clock, stored, valid, ordered, made, quiet, _, equation, _, reverseSlots, read, noNarrow, row⟩ :=
    opening_comparison_sel (fr := fr) calculus mode moderate γ nonneg budget accuracy pw large one
  obtain ⟨s, U, W, hs, cut, points, reads, stores, stages, admissible, compare, slices, σ, rr, hσ, hrr, rc⟩ :=
    row.on_readings calculus moderate.1.1 stored ordered valid
      startSlices.old startSlices.new noNarrow
  have room : (V.extend (H.endpoint.readingSegment hs cut points)).ReadsRoom :=
    (Segment.readsRoom_of_uncut V (V.uncut_of_changes noNarrow)).readingCut hs cut points hσ hrr rc
  let G := H.endpoint.selectedCut hs cut points
  let S := H.endpoint.readingSegment hs cut points
  let B := V.extend S
  let q : CommonInputs J G.endpoint R.mode.fresh := ⟨p.ordinary, p.count, p.base, p.free⟩
  have maps := H.endpoint.readingSegment_maps hs cut points
  have input : H.endpoint.inputAt G.endpoint S.earlier = id := maps.1
  have idx : H.endpoint.indexAt G.endpoint S.earlier = s := maps.2
  have kept : H.endpoint.AnchorsKept G.endpoint S.earlier :=
    Eventually.of_forall fun i => by rw [input, idx]; rfl
  have trans := equation.extend_kept S.earlier kept (l := fresh) rfl
    (fun x => by rw [input]; rfl)
  rw [idx] at trans
  have project (x) : proj.project (B.atStart x) = q.project x := by
    have same : H.endpoint.inputAt G.endpoint S.earlier = id :=
      (H.endpoint.readingSegment_maps hs cut points).1
    rw [Segment.atStart, Endpoint.inputAt_trans V.earlier S.earlier, Function.comp_apply, same]
    exact read x
  have pos : ∀ᶠ i in atTop, 0 < B.hitScale R.ambientReferenceTransverse i :=
    compare.2.2.2.2.2.2.2.2.1.mono fun _ h => h.1
  have noWrites : B.quietEnd := by
    apply quiet.extend S
    intro d mem
    change d ∈ ([.select, .narrow U W] : List (Change H.endpoint.m H.endpoint.k)) at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> simp [Change.instructions, Instruction.writesSlot]
  exact ⟨TW, mW, kW, nW, dW, FW, bW, G.endpoint.slots, G.endpoint.anchors, G, B, time ∘ s,
    q, proj, fresh, retain, clock, reads, stores, admissible, stages,
    made.no_store V.earlier S.earlier rfl, noWrites, pairedThroughSel.start _ _ _ _ _ _ _,
    trans, Endpoint.StableThrough.refl _ pos, reverseSlots.extend S.earlier, project, room, slices, compare⟩

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.opening_with_readings_sel
