import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.BoundedOutputCut
import Hilbert16.CleanRoom.Tools.LayoutAlongCut
import Hilbert16.CleanRoom.Tools.LiteralSlots
import Hilbert16.CleanRoom.Tools.MeasuredMemberCut
import Hilbert16.CleanRoom.Tools.MemberAlongCut
import Hilbert16.CleanRoom.Tools.RestrictionTailRoom
/-! # The parts of a measured member kept by a final cut

A measured member followed by a selected product cut of its final chart keeps,
with the carried layout, its regularity, its active part from the same start and
its field bound, without any control of the carried layout.
Source: `05-elimination.tex:598–605,636–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

variable {X I V J E : Endpoint source} {e r : ℕ}

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A measured member followed by a selected product cut of its final chart
keeps its regularity, its active part and its field bound with the carried
layout. -/
theorem MeasuredMember.readingCut_parts (calculus : Packages.FormulaPacketClosure source)
    {i : Fin (X.d+1)} {B : Segment X I V} {plan : List (PendingStep I.m I.k)}
    {refs : Fin r ↪ Fin (I.n+I.k)} {p : Retention I J} {s : ℕ → ℕ} {w : StageWidth J}
    {M order accuracy : ℕ} {D : PrefixData J} {C : Segment X J E} {L : Layout C e r} {st : ℕ}
    (h : MeasuredMember i B plan refs p s w M order accuracy D C L st)
    {t : ℕ → ℕ} (ht : StrictMono t) {U : Set (Space E.n)} {W : Set (Space E.k)}
    (cut : Stage.cuttable E.slots U W) (points : ∀ a, E.anchors.point (t a) ∈ productSet U W) :
    ∃ ok' : (L.readingCut calculus ht cut points).Regular,
      KeepsActive B plan p s w (C.extend (E.readingSegment ht cut points)) st ∧
      ∀ x ∈ (E.selectedCut ht cut points).endpoint.field.core.realDomain,
        let r := w.current J ((C.extend (E.readingSegment ht cut points)).atStart x)
        0 < r ∧ |((E.selectedCut ht cut points).endpoint.slots
          ((C.extend (E.readingSegment ht cut points)).outputSlot i ok'.1.slots)).value x| ≤ r ^ M := by
  let S := E.readingSegment ht cut points
  let Z := (E.selectedCut ht cut points).endpoint
  let G := C.extend S
  obtain ⟨ok,kept,_,_,_,field,_,_,_,_,_⟩ := h
  have regular : (L.readingCut calculus ht cut points).Regular :=
    (L.alongCut_regular ok ht cut points
      (fun i j eq => C.boundedOutput_readingCut calculus ht cut points (L.bounded_records i j eq))).1
  have input : G.atStart = C.atStart := by
    rw [Segment.extend_atStart,show S.atStart = id from (E.readingSegment_maps ht cut points).1,
      Function.comp_id]
  have sub : Z.field.core.realDomain ⊆ E.field.core.realDomain := (cut.choose 0).2.2.2
  refine ⟨regular, kept.extend_quiet_at S rfl, ?_⟩
  intro x inside
  have slot : G.outputSlot i regular.1.slots = C.outputSlot i ok.1.slots := by
    apply Fin.ext
    rw [Segment.extend_outputSlot_of_plain C S (E.readingSegment_plain ht cut points) i ok.1.slots
      S.earlier.d_le regular.1.slots]
    exact (E.readingSegment_plain ht cut points).outputSlot_val _ _
  change 0 < w.current J (G.atStart x) ∧
    |(Z.slots (G.outputSlot i regular.1.slots)).value x| ≤ (w.current J (G.atStart x)) ^ M
  rw [input,slot]
  exact field x (sub inside)

#print axioms MeasuredMember.readingCut_parts

end Hilbert16.CleanRoom
