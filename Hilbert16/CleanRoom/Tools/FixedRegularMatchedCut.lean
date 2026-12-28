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
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedReplayHits
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.FixedRegularContinuation
import Hilbert16.CleanRoom.Tools.FixedRegularReplay
import Hilbert16.CleanRoom.Tools.RegularContinuationReceipt
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.FlagSequences.ExponentTransport
/-! # Exact hits on the fixed regular continuation

After the matched active list on the chosen initial chart, the
common product cut reads the original inputs and scales exactly.
It preserves both the actual completed active boundary and the
power room of the chosen starting width. Source:
`04-calculus.tex:1121–1133`, `05-elimination.tex:636–659`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X W J : Endpoint source}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual fixed-start continuation supplies the exact active
prefix and its common reading cut, with its own matched room. -/
theorem fixed_regular_matched_cut_of_receipt
    (B : Segment X X W) (plain : B.Plain) (hits : B.Hits)
    (dim : W.n = X.n) (active : 0 < B.shape.length) (structural : ∀ c ∈ B.changes, c.Structural)
    (p : Retention X J) (t v : ℕ → ℕ) (start : p.LiteralStart t) (hv : StrictMono v) (clock : t = B.index ∘ v)
    (ρ : ℕ → ℝ) (pw : ℕ) (unit : ∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1) (lim : Tendsto ρ atTop (𝓝 0))
    (room : RoomIn J.anchors.point ρ pw (frozenSlice p.free J.anchors.point) J.field.core.realDomain)
    (receipt : RegularContinuationReceipt B p ρ) :
    ∃ (K : Endpoint source) (C : Segment X J K) (g : Retention W K) (s : ℕ → ℕ)
      (u : ℕ → ℕ) (hu : StrictMono u) (O : Set (Space K.n)) (F : Set (Space K.k))
      (cut : Stage.cuttable K.slots O F) (keep : ∀ a, K.anchors.point (u a) ∈ productSet O F),
      let U := (K.selectedCut hu cut keep).endpoint
      ∃ (S : Segment W K U) (power : ℕ),
      let Q := C.extend S.suffix
      C.retention = p ∧ C.clock = t ∧ C.changes.length = B.changes.length ∧
      (∀ c ∈ C.changes, c.Structural) ∧ 0 < C.shape.length ∧
      (∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a)) ∧
      C.literalFactors = B.literalFactors.map (Hilbert16.FlagSequences.extendScaleCoefficient C.retention.node) ∧
      g.LiteralStart s ∧ g.sameInsertion p ∧ S.retention = g ∧ S.clock = s ∧ S.Hits ∧ S.atStart = id ∧
      S.changes = [.select,.narrow O F] ∧
      Q.Hits ∧ (∀ x ∈ U.field.core.realDomain, Q.input x = B.input (S.input x)) ∧
      J.AnchorsKept U Q.earlier ∧ 1 ≤ power ∧
      RoomIn U.anchors.point (ρ ∘ J.indexAt U Q.earlier) power
        (frozenSlice S.retention.free U.anchors.point) U.field.core.realDomain := by
  obtain ⟨Tag,M,K₀,N,d,G,c,Y,A,H,g,s,earlier,align,chron,ins,primitive,kept,power,hpower,roomK⟩ :=
    receipt
  let K := H.endpoint
  obtain ⟨C,ret,time,length,struct,activeC,keepC,clk,compare,literal⟩ :=
    B.replay_fixed_regular_start plain structural active p t start.starts earlier align g s chron ins primitive
  have actualIns : g.sameInsertion C.retention := by rw [ret]; exact ins
  obtain ⟨u,hu,O,F,cut,keep,S,same,clockS,hitS,inputS,indexS,steps,hitQ,map,roomU⟩ :=
    B.completed_replay_hits_with_cut plain hits C g s chron primitive actualIns start.count clk compare
  let U := (K.selectedCut hu cut keep).endpoint
  let Q := C.extend S.suffix
  have gs : g.LiteralStart s := Or.inr ⟨chron,chron.1.formulas,chron.1.leading,primitive⟩
  have sub : K.indexAt U S.suffix.earlier = u := (K.readingSegment_maps hu cut keep).2
  have index : J.indexAt U Q.earlier = J.indexAt K earlier ∘ u := by
    change J.indexAt U (C.earlier.trans S.suffix.earlier) = _
    rw [Endpoint.indexAt_trans C.earlier S.suffix.earlier,sub]
  have aligned : J.AnchorsKept U Q.earlier := by
    filter_upwards [hu.tendsto_atTop.eventually kept] with a ha
    change J.inputAt U (C.earlier.trans S.suffix.earlier) (U.anchors.point a) = _
    rw [Endpoint.inputAt_trans C.earlier S.suffix.earlier,Function.comp_apply,show K.inputAt U S.suffix.earlier = id from inputS,index]
    exact ha
  have nonnegUnit : ∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1 := unit.mono fun _ h => ⟨h.1.le,h.2⟩
  have unitK : ∀ᶠ a in atTop, 0 ≤ (ρ ∘ J.indexAt K earlier) a ∧ (ρ ∘ J.indexAt K earlier) a ≤ 1 :=
    (Endpoint.indexAt_strictMono earlier).tendsto_atTop.eventually nonnegUnit
  have roomCut := roomU unitK roomK
  have roomFinal : RoomIn U.anchors.point (ρ ∘ J.indexAt U Q.earlier) power
      (frozenSlice S.retention.free U.anchors.point) U.field.core.realDomain := by
    rw [index]
    exact roomCut
  exact ⟨K,C,g,s,u,hu,O,F,cut,keep,S,power,ret,time,length,struct,activeC,keepC,literal,gs,ins,same,clockS,hitS,inputS,
    steps,hitQ,map,aligned,hpower,roomFinal⟩

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A fixed-start continuation supplies the receipt on the chosen
initial chart. -/
theorem fixed_regular_matched_cut (replay : FixedRegularContinuation source)
    (B : Segment X X W) (plain : B.Plain) (hits : B.Hits)
    (dim : W.n = X.n) (active : 0 < B.shape.length) (structural : ∀ c ∈ B.changes, c.Structural)
    (p : Retention X J) (t v : ℕ → ℕ) (start : p.LiteralStart t) (hv : StrictMono v) (clock : t = B.index ∘ v)
    (ρ : ℕ → ℝ) (pw : ℕ) (unit : ∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1) (lim : Tendsto ρ atTop (𝓝 0))
    (room : RoomIn J.anchors.point ρ pw (frozenSlice p.free J.anchors.point) J.field.core.realDomain) :
    ∃ (K : Endpoint source) (C : Segment X J K) (g : Retention W K) (s : ℕ → ℕ)
      (u : ℕ → ℕ) (hu : StrictMono u) (O : Set (Space K.n)) (F : Set (Space K.k))
      (cut : Stage.cuttable K.slots O F) (keep : ∀ a, K.anchors.point (u a) ∈ productSet O F),
      let U := (K.selectedCut hu cut keep).endpoint
      ∃ (S : Segment W K U) (power : ℕ),
      let Q := C.extend S.suffix
      C.retention = p ∧ C.clock = t ∧ C.changes.length = B.changes.length ∧
      (∀ c ∈ C.changes, c.Structural) ∧ 0 < C.shape.length ∧
      (∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a)) ∧
      C.literalFactors = B.literalFactors.map (Hilbert16.FlagSequences.extendScaleCoefficient C.retention.node) ∧
      g.LiteralStart s ∧ g.sameInsertion p ∧ S.retention = g ∧ S.clock = s ∧ S.Hits ∧ S.atStart = id ∧
      S.changes = [.select,.narrow O F] ∧
      Q.Hits ∧ (∀ x ∈ U.field.core.realDomain, Q.input x = B.input (S.input x)) ∧
      J.AnchorsKept U Q.earlier ∧ 1 ≤ power ∧
      RoomIn U.anchors.point (ρ ∘ J.indexAt U Q.earlier) power
        (frozenSlice S.retention.free U.anchors.point) U.field.core.realDomain := by
  exact fixed_regular_matched_cut_of_receipt B plain hits dim active structural p t v start hv clock ρ pw unit lim room
    (replay X W J B plain hits dim active structural p t v start.starts hv clock ρ pw unit lim room)

#print axioms fixed_regular_matched_cut_of_receipt
#print axioms fixed_regular_matched_cut

end Hilbert16.CleanRoom.InductionCases
