import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AdmittedRegularStart
import Hilbert16.CleanRoom.Tools.AdmittedReplayAnchors
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.HistoryKeepsSlices
import Hilbert16.CleanRoom.Tools.LiteralSlots
import Hilbert16.CleanRoom.Tools.ReplayKinds
import Hilbert16.CleanRoom.Tools.ReplayRoom
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.TraceChangeLift
import Hilbert16.FlagSequences.ExponentTransport
/-! # Exact hits on the active block replayed on an admitted chart

The active block replayed on an admitted chart, followed by a common
product cut, reads the original inputs exactly. It keeps the anchors of
the admitted chart and its power room, and the old names keep their
positions. No retest of the admitted chart is used.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–262,636–673,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X W J K : Endpoint source}

/-- A replayed operation is of the same kind as the original one, so a
replay of operations keeping rooms keeps rooms. -/
theorem Retention.Trace.keepsRoom {E D E' D' : Endpoint source} {p : Retention E D} {r : Retention E' D'}
    {is js : List Instruction} (h : p.Trace r is js) (allowed : ∀ i ∈ is, i.KeepsRoom) :
    ∀ j ∈ js, j.KeepsRoom := by
  induction h with
  | nil => intro j hj; cases hj
  | @cons E D E₁ D₁ E' D' p q r i j is js actual passive record rest ih =>
    intro j' hj'
    rcases List.mem_cons.mp hj' with rfl | hj'
    · have hi := allowed i (by simp)
      rcases record.1 with ⟨_,hi',hj⟩ | ⟨_,_,_,_,hi',hj,_⟩ | ⟨_,_,hi',hj⟩ |
        ⟨_,_,_,_,hi',hj,_⟩ | ⟨_,_,_,_,_,_,_,_,_,hi',hj,_⟩ |
        ⟨_,_,_,_,hi',hj,_,_⟩ | ⟨hi',hj⟩ | ⟨hi',hj⟩
      all_goals (rw [hi'] at hi; rw [hj]; exact hi)
    · exact ih (fun i hi => allowed i (by simp [hi])) j' hj'
  | selected actual passive same _ _ _ rest ih =>
    intro j' hj'
    rcases List.mem_cons.mp hj' with rfl | hj'
    · trivial
    · exact ih allowed j' hj'

/-- A slice of frozen free inputs does not see a recast of its positions. -/
theorem frozenSlice_comp_cast {N K a a' : ℕ} (h : a' = a) (free : Fin a → Fin K) (x : ℕ → Space (N + K)) :
    frozenSlice (free ∘ Fin.cast h) x = frozenSlice free x := by
  subst h
  rfl

/-- Heterogeneously equal order embeddings have the same values. -/
theorem heq_embedding_val {a a' c c' : ℕ} (ha : a = a') (hc : c = c') {f : Fin a ↪o Fin c}
    {g : Fin a' ↪o Fin c'} (e : HEq f g) (i : Fin a') : (g i).val = (f (Fin.cast ha.symm i)).val := by
  subst ha
  subst hc
  rw [eq_of_heq e]
  rfl

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The active block replayed operation by operation on an admitted
chart, followed by a common product cut, gives the exact active prefix
with its anchors and its power room. -/
theorem Segment.admitted_regular_matched_cut (B : Segment X X W) (plain : B.Plain) (hits : B.Hits)
    (active : 0 < B.shape.length) (replayable : ∀ c ∈ B.changes, c.Replayable)
    (roomy : ∀ j ∈ W.instructions.drop X.path.length, j.KeepsRoom)
    (q : Retention X J) (t : ℕ → ℕ) (qadm : q.Admitted t)
    (earlier : J.Earlier K) (p : Retention W K) (s : ℕ → ℕ) (padm : p.Replays s) (ins : p.sameInsertion q)
    {js : List Instruction} (trace : q.Trace p (W.instructions.drop X.path.length) js)
    (ρ : ℕ → ℝ) (pw : ℕ) (unit : ∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1)
    (room : RoomIn J.anchors.point ρ pw (frozenSlice q.free J.anchors.point) J.field.core.realDomain) :
    ∃ (C : Segment X J K) (u : ℕ → ℕ) (hu : StrictMono u) (O : Set (Space K.n)) (F : Set (Space K.k))
      (cut : Stage.cuttable K.slots O F) (keep : ∀ a, K.anchors.point (u a) ∈ productSet O F),
      let U := (K.selectedCut hu cut keep).endpoint
      ∃ S : Segment W K U,
      let Q := C.extend S.suffix
      C.retention = q ∧ C.clock = t ∧ C.changes.length = B.changes.length ∧
      (∀ c ∈ C.changes, c.Structural) ∧ 0 < C.shape.length ∧ List.Forall₂ Shape.Replayed B.shape C.shape ∧
      (∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a)) ∧
      C.literalFactors = B.literalFactors.map (Hilbert16.FlagSequences.extendScaleCoefficient C.retention.node) ∧
      (∀ j : Fin (X.d+1), (p.slot (Fin.castLE (Nat.succ_le_succ B.earlier.d_le) j)).val = (C.retention.slot j).val) ∧
      S.retention = p ∧ S.clock = s ∧ S.Hits ∧ S.atStart = id ∧ S.changes = [.select,.narrow O F] ∧
      Q.Hits ∧ (∀ x ∈ U.field.core.realDomain, Q.input x = B.input (S.input x)) ∧
      J.AnchorsKept U Q.earlier ∧
      RoomIn U.anchors.point (ρ ∘ J.indexAt U Q.earlier) pw
        (frozenSlice S.retention.free U.anchors.point) U.field.core.realDomain ∧
      (X.history.chain.cutsKeepSlices → J.history.chain.cutsKeepSlices →
        RoomIn U.anchors.point (fun _ => 1) 0 (frozenSlice U.oldFree U.anchors.point)
          U.field.core.realDomain) := by
  obtain ⟨C,ret,time,length,struct,shapes,replayed,keepC,clk,compare,literal⟩ :=
    B.replay_admitted_start plain replayable q t qadm.starts earlier p s padm.stage trace
  have names (j : Fin (X.d+1)) :
      (p.slot (Fin.castLE (Nat.succ_le_succ B.earlier.d_le) j)).val = (C.retention.slot j).val := by
    have own : q.NameAt j.val (q.slot j).val := fun x hx => by rw [Fin.ext hx]
    rw [ret]
    exact trace.nameAt (Nat.lt_succ_iff.mp j.isLt) own _ rfl
  have slots (j : Fin (X.d+1)) : (C.retention.slot j).val = (p.slot (B.outputSlot j hits.slots)).val := by
    have own : q.NameAt j.val (q.slot j).val := fun x hx => by rw [Fin.ext hx]
    rw [ret]
    exact (trace.nameAt (Nat.lt_succ_iff.mp j.isLt) own _ (plain.outputSlot_val j hits.slots)).symm
  have ins' : p.sameInsertion C.retention := by rw [ret]; exact ins
  obtain ⟨u,hu,O,V,cut,keep,S,same,clockS,hitS,inputS,_,steps,hitQ,_,map,roomU,rootU⟩ :=
    B.admitted_replay_hits_with_cut_and_clock plain hits C p s padm ins' slots clk compare
  have allowed : ∀ j ∈ js, j.KeepsRoom := trace.keepsRoom roomy
  have pass : q.Passive := qadm.chronological.2.1
  have traceC : C.retention.Trace p (W.instructions.drop X.path.length) js := by rw [ret]; exact trace
  have startC : C.retention.SameStage C.clock := by rw [ret,time]; exact qadm.stage
  have passC : C.retention.Passive := by rw [ret]; exact pass
  have kept : J.AnchorsKept K C.earlier :=
    B.admitted_replay_anchorsKept hits C p s padm.stage startC passC clk compare traceC allowed
  let U := (K.selectedCut hu cut keep).endpoint
  let Q := C.extend S.suffix
  have sub : K.indexAt U S.suffix.earlier = u := (K.readingSegment_maps hu cut keep).2
  have index : J.indexAt U Q.earlier = J.indexAt K C.earlier ∘ u := by
    change J.indexAt U (C.earlier.trans S.suffix.earlier) = _
    rw [Endpoint.indexAt_trans C.earlier S.suffix.earlier,sub]
  have aligned : J.AnchorsKept U Q.earlier := by
    filter_upwards [hu.tendsto_atTop.eventually kept] with a ha
    change J.inputAt U (C.earlier.trans S.suffix.earlier) (U.anchors.point a) = _
    rw [Endpoint.inputAt_trans C.earlier S.suffix.earlier,Function.comp_apply,
      show K.inputAt U S.suffix.earlier = id from inputS,index]
    exact ha
  have nonnegUnit : ∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1 := unit.mono fun _ h => ⟨h.1.le,h.2⟩
  have freeK : K.k = J.k := trace.instructions.2.2.2
  have hfree (j : Fin W.k) : (p.free j).val = ((q.free ∘ Fin.cast B.sameFree.symm) j).val :=
    heq_embedding_val B.sameFree freeK.symm ins.2.1 j
  have roomJ : RoomIn J.anchors.point ρ pw (frozenSlice (q.free ∘ Fin.cast B.sameFree.symm) J.anchors.point)
      J.field.core.realDomain := by
    rw [frozenSlice_comp_cast]
    exact room
  have roomK := trace.room allowed (q.free ∘ Fin.cast B.sameFree.symm) p.free hfree roomJ nonnegUnit C.earlier
  have unitK : ∀ᶠ a in atTop, 0 ≤ (ρ ∘ J.indexAt K C.earlier) a ∧ (ρ ∘ J.indexAt K C.earlier) a ≤ 1 :=
    (Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually nonnegUnit
  have roomFinal : RoomIn U.anchors.point (ρ ∘ J.indexAt U Q.earlier) pw
      (frozenSlice S.retention.free U.anchors.point) U.field.core.realDomain := by
    rw [index]
    exact roomU unitK roomK
  have roomRoot (cutsX : X.history.chain.cutsKeepSlices) (cutsJ : J.history.chain.cutsKeepSlices) :
      RoomIn U.anchors.point (fun _ => 1) 0 (frozenSlice U.oldFree U.anchors.point)
        U.field.core.realDomain := by
    have uncut {i : Instruction} (h : i.KeepsRoom) : i.noCut := by
      cases i <;> first | trivial | exact h.elim
    have cutsW := B.earlier.cutsKeepSlices_uncut cutsX
      (fun j hj => uncut (roomy j (by simpa only [Endpoint.instructions, List.length_map] using hj)))
    have cutsK := earlier.cutsKeepSlices_uncut cutsJ fun j hj => by
      rw [trace.instructions.1,List.drop_left] at hj
      exact uncut (allowed j hj)
    exact rootU cutsW cutsK
  exact ⟨C,u,hu,O,V,cut,keep,S,ret,time,length,struct,by rw [shapes]; exact active,replayed,keepC,literal,names,
    same,clockS,hitS,inputS,steps,hitQ,map,aligned,roomFinal,roomRoot⟩

#print axioms Retention.Trace.keepsRoom
#print axioms frozenSlice_comp_cast
#print axioms heq_embedding_val
#print axioms Segment.admitted_regular_matched_cut

end Hilbert16.CleanRoom
