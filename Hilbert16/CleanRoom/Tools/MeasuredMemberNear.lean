import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.OutputNear
import Hilbert16.CleanRoom.Tools.PromotionReferenceAlignment
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
/-! # Measured members bounded near the anchors

A measured member whose distinguished output is bounded by the power of its
width only at the points with the free inputs of an anchor and ordinary inputs
on a fixed ball about the base. This is the bound of a member which reads the
free inputs while its width is a promoted ordinary input: along a regime on
which that input tends to zero first, no bound on the whole domain holds. Its
record accuracy is read at its own start anchors. A measured member of an
aligned block is such a member, and the bound is carried to selected copies of
the member as the bound on the whole domain is.
Source: `05-elimination.tex:84–98,636–673,818–869,943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

section

variable {X I V J E : Endpoint source}

/-- A measured member whose distinguished output is bounded by the power of
its width near the anchors, as in `Segment.OutputNear`.
Source: `05-elimination.tex:84–98,636–673,818–869,943–968`. -/
def MeasuredMemberNear (i : Fin (X.d + 1)) (B : Segment X I V)
    (plan : List (PendingStep I.m I.k))
    (refs : Fin r ↪ Fin (I.n + I.k)) (p : Retention I J) (s : ℕ → ℕ)
    (w : StageWidth J) (M order accuracy : ℕ) (D : PrefixData J)
    (C : Segment X J E) (L : Layout C e r) (start : ℕ := B.changes.length) : Prop :=
  let ρ := w.current J ∘ J.anchors.point
  ∃ ok : L.Regular,
    KeepsActive B plan p s w C start ∧
    L.consumes ∧
    (∀ i, L.records i = p.position (refs i)) ∧
    (∀ j, j ∈ range L.exogenous ↔ j ∉ range p.position) ∧
    C.OutputNear (C.outputSlot i ok.1.slots) w M ∧
    L.Controlled D ρ order (some accuracy) ∧
    L.ExogenousAnchorsKept ∧
    L.RecordError (C.hitScale ρ) (fun a j => J.anchors.point (J.indexAt E C.earlier a) (L.records j)) accuracy

variable {B : Segment X I V} {C : Segment X J E} {L : Layout C e r}
  {p : Retention I J} {s : ℕ → ℕ} {w : StageWidth J} {i : Fin (X.d+1)}
  {plan : List (PendingStep I.m I.k)} {refs : Fin r ↪ Fin (I.n+I.k)}
  {M order accuracy : ℕ} {D : PrefixData J}

/-- A measured member whose records are measured at its own start anchors is
bounded near the anchors, with that record accuracy. -/
theorem MeasuredMember.near_of_start {st : ℕ} (h : MeasuredMember i B plan refs p s w M order accuracy D C L st)
    (error : L.RecordError (C.hitScale (w.current J ∘ J.anchors.point))
      (fun a j => J.anchors.point (J.indexAt E C.earlier a) (L.records j)) accuracy) :
    MeasuredMemberNear i B plan refs p s w M order accuracy D C L st := by
  obtain ⟨ok,keeps,consume,records,extra,field,controlled,kept,_⟩ := h
  exact ⟨ok,keeps,consume,records,extra,Segment.OutputNear.of_whole field,controlled,kept,error⟩

/-- A measured member of an aligned block on a start is bounded near the
anchors, with its record accuracy at its own start anchors. -/
theorem MeasuredMember.near (h : MeasuredMember i B plan refs p s w M order accuracy D C L)
    (start : p.Starts s) (aligned : B.ReferenceAligned) :
    MeasuredMemberNear i B plan refs p s w M order accuracy D C L := by
  have error := h.record_error_at_aligned_reference start aligned
  obtain ⟨ok,keeps,consume,records,extra,field,controlled,kept,_⟩ := h
  exact ⟨ok,keeps,consume,records,extra,Segment.OutputNear.of_whole field,controlled,kept,error⟩

end

namespace Segment

variable {X J E X' J' E' : Endpoint source} {C : Segment X J E} {D : Segment X' J' E'}

/-- The distinguished stored slot and its width are the same functions on the
selected copy, and the anchors of the copy are those of the original along a
strictly increasing clock, so the bound near the anchors is carried over. -/
theorem selected_output_near {s u v : ℕ → ℕ} (physical : X.SelectedFields X' s)
    (start : J.SelectedFields J' u) (final : E.SelectedFields E' v) (hv : StrictMono v)
    (map : HEq D.atStart C.atStart) (names : HEq D.retention.slot C.retention.slot)
    {w : StageWidth J} {w' : StageWidth J'} (width : HEq w' w)
    (i : Fin (X.d+1)) (j : Fin (X'.d+1)) (index : i.val = j.val)
    (old : X.d ≤ E.d) (new : X'.d ≤ E'.d) (M : ℕ)
    (bound : C.OutputNear (C.outputSlot i old) w M) :
    D.OutputNear (D.outputSlot j new) w' M := by
  obtain ⟨_,HX,rfl,_,_,_⟩ := physical
  obtain ⟨_,HJ,rfl,_,_,_⟩ := start
  obtain ⟨_,HE,rfl,_,points,_⟩ := final
  have input := eq_of_heq map
  have same := eq_of_heq width
  subst w'
  have slot : j = i := Fin.ext index.symm
  subst j
  have outputSlot : D.outputSlot i new = C.outputSlot i old := by
    apply Fin.ext
    change (D.retention.slot i).val = (C.retention.slot i).val
    rw [eq_of_heq names]
    rfl
  have anchors : HE.endpoint.anchors.point = E.anchors.point ∘ v := points
  obtain ⟨radius,hr,near⟩ := bound
  refine ⟨radius,hr,?_⟩
  filter_upwards [hv.tendsto_atTop.eventually near] with a ha
  intro x hx free ord
  rw [anchors] at free
  change 0 < w.current J (D.atStart x) ∧
    |(E.slots (D.outputSlot i new)).value x| ≤ (w.current J (D.atStart x))^M
  rw [input, outputSlot]
  exact ha x hx free ord

end Segment

#print axioms MeasuredMember.near_of_start
#print axioms MeasuredMember.near
#print axioms Segment.selected_output_near

end Hilbert16.CleanRoom
