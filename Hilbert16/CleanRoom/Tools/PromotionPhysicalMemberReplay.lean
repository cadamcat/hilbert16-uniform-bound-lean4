import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.Schur.TransverseInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalCenter
import Hilbert16.CleanRoom.Tools.ProjectedRetestedPhysicalReference
import Hilbert16.CleanRoom.Tools.PromotionActualSectionPair
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.PromotionPhysicalCenterRetested
import Hilbert16.CleanRoom.Tools.PromotionSelectedMemberSegment
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
/-! # The chosen lower member on its actual physical reference

Select the completed lower hits of the member itself. Construct
the matched physical parents, read their existing immediate
sections, and replay precisely the same lower suffix, including
the original correction offsets. Source:
`05-elimination.tex:383–401,636–673,838–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Z J E : Endpoint source} {i : Fin (X.d+1)} {r : ℕ} {j : Fin (Z.d+1)} {l : ℕ}
  {oldClock : ℕ → ℕ} {w : ℕ → ℝ} (C : Segment Z J E)

private theorem selected_dimensions {U V : Endpoint source} {t : ℕ → ℕ}
    (h : U.SelectedFields V t) : U.n = V.n ∧ U.k = V.k := by
  obtain ⟨_,_,rfl,_,_,_⟩ := h
  exact ⟨rfl,rfl⟩

private theorem selected_passive_ordinary {X X' I I' : Endpoint source}
    {s t : ℕ → ℕ} (Xsel : X.SelectedFields X' s) (Isel : I.SelectedFields I' t)
    (p : Retention X I) (q : Retention X' I') (hp : p.Passive) (hq : q.Passive) :
    HEq q.ordinary p.ordinary := by
  obtain ⟨_,_,rfl,_,_,_⟩ := Xsel
  obtain ⟨_,_,rfl,_,_,_⟩ := Isel
  apply heq_of_eq
  ext j
  exact (hq.1 j).trans (hp.1 j).symm

/-- Replaying the same finite scalar tuple preserves the selected name map. -/
private theorem selected_literal_slots {X I X' I' : Endpoint source}
    {s t : ℕ → ℕ} (physical : X.SelectedFields X' s) (chart : I.SelectedFields I' t)
    (p : Retention X I) (q : Retention X' I') (oldCount : X.d = I.d)
    (newCount : X'.d = I'.d) : HEq q.slot p.slot := by
  obtain ⟨_, _, rfl, _, _, _⟩ := physical
  obtain ⟨_, _, rfl, _, _, _⟩ := chart
  apply heq_of_eq
  ext i
  exact congrArg Fin.val ((q.slot_eq_cast newCount i).trans (p.slot_eq_cast oldCount i).symm)

/-- The selected measured member has actual ambient parents,
complete original axis and exact old maps at every replayed stage.
Its new lower retest has the same passive insertion and identity
clock. -/
structure ProjectedPhysicalMemberWith (Start : ∀ {U V : Endpoint source}, Retention U V → Prop)
    (i : Fin (X.d+1)) (r : ℕ) (j : Fin (Z.d+1)) (l : ℕ) (oldClock : ℕ → ℕ) (w : ℕ → ℝ) where
  center : ProjectedPhysicalCenter X Z oldClock w
  axis : center.HasAxis i r j l
  ambient : Endpoint source
  lower : Endpoint source
  zeroSection : SectionOf ambient lower
  retain : Retention center.ambient ambient
  starts : Start retain
  a : ℕ → ℕ
  strictA : StrictMono a
  centerClock : center.selection = C.index ∘ a
  lowerFields : J.SelectedFields lower (J.indexAt E C.earlier ∘ a)
  final : Endpoint source
  member : Segment center.lower lower final
  t : ℕ → ℕ
  strictT : StrictMono t
  hits : member.Hits
  startClock : member.clock = id
  clock : member.index = t
  startIndex : lower.indexAt final member.earlier = t
  lowerInputs : ∀ i : Fin center.lower.n,
    (retain.ordinary (Fin.cast center.zeroSection.1.symm i.castSucc)).val = (member.retention.ordinary i).val
  transverseInput : (retain.ordinary (Fin.cast center.zeroSection.1.symm (Fin.last center.lower.n))).val = lower.n
  freeInputs : ∀ i : Fin center.lower.k,
    (retain.free (Fin.cast center.zeroSection.2.1.symm i)).val = (member.retention.free i).val
  finalFields : E.SelectedFields final (a ∘ t)
  changes : HEq member.changes C.changes
  startMap : HEq member.atStart C.atStart
  inputMap : HEq member.input C.input
  positions : HEq member.retention.position C.retention.position
  nodes : HEq member.retention.node C.retention.node
  retainedFree : HEq member.retention.free C.retention.free
  retainedOrdinary : HEq member.retention.ordinary C.retention.ordinary
  retainedSlots : HEq member.retention.slot C.retention.slot
  free : HEq member.oldFree C.oldFree
  stages : ∀ j ≤ (E.instructions.drop J.path.length).length, ∃ s : ℕ → ℕ, StrictMono s ∧
    (E.atStep (J.path.length+j)).SelectedFields (final.atStep (lower.path.length+j)) s ∧
    ∃ (old : (E.atStep (J.path.length+j)).Earlier E) (new : (final.atStep (lower.path.length+j)).Earlier final),
      HEq ((final.atStep (lower.path.length+j)).inputAt final new) ((E.atStep (J.path.length+j)).inputAt E old) ∧
      ∃ (p : J.Earlier (E.atStep (J.path.length+j))) (q : lower.Earlier (final.atStep (lower.path.length+j))),
        HEq (lower.inputAt _ q) (J.inputAt _ p)
  physicalValue : ∀ i, ambient.anchors.point i zeroSection.transverseIndex = w (C.index (a i))
  parent : ∃ (U K : Endpoint source) (before : K.Earlier J) (sec : SectionOf U K)
    (R : Segment U U ambient) (tail : List Instruction),
    J.instructions = K.instructions ++ tail ∧ (∀ i ∈ tail, i = .select) ∧
    U.SameCalculatedFields ambient ∧ ambient.instructions = U.instructions ++ [.select,.select,.adjust] ∧ HEq (U.inputAt ambient R.earlier) (id : Space (U.n+U.k) → Space (U.n+U.k)) ∧
    U.indexAt ambient R.earlier = U.indexAt J (sec.2.2.2.1.trans before) ∘ (J.indexAt E C.earlier ∘ a) ∧
    ∀ i, HEq (ambient.anchors.point i) (Function.update
      (U.inputAt J (sec.2.2.2.1.trans before) (J.anchors.point (J.indexAt E C.earlier (a i))))
      sec.transverseIndex (w (C.index (a i))))
  ambientNodes : HEq retain.node C.retention.node
  ambientFree : HEq retain.free C.retention.free

/-- The selected measured member whose ambient comparison is a literal start. -/
abbrev ProjectedPhysicalMember (i : Fin (X.d+1)) (r : ℕ) (j : Fin (Z.d+1)) (l : ℕ)
    (oldClock : ℕ → ℕ) (w : ℕ → ℝ) :=
  ProjectedPhysicalMemberWith C (fun p => p.LiteralStart id) i r j l oldClock w

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5500000 in
/-- Reconstruct the physical ambient and literal selected lower
member at the actual completed hits, for any nontrivial insertion. -/
theorem projected.physical_member_replay
    (projection : projected X i r Z j l oldClock w) (positive : 0 < r)
    (literal : C.retention.LiteralStart C.clock) (hits : C.Hits) (added : Z.n+Z.k < J.n+J.k) :
    Nonempty (ProjectedPhysicalMember C i r j l oldClock w) := by
  have neq : Z ≠ J := by intro eq; rw [eq] at added; omega
  obtain ⟨chron,_,_,primitive⟩ := literal.resolve_left (fun ⟨eq,_,_⟩ => neq eq)
  let ref := J.indexAt E C.earlier
  have href : StrictMono ref := Endpoint.indexAt_strictMono C.earlier
  obtain ⟨H,v,G,D,sec,g,axis,hv,⟨a,ha,eq⟩,time,fields,starts,ins,_,width,parent⟩ :=
    projection.physical_reference_of_retested_lower positive C.retention chron primitive ref href
  have selection : H.selection = C.index ∘ a := (time.trans (congrArg (C.clock ∘ ·) eq)).trans rfl
  have gne : H.ambient ≠ G := by
    intro same
    have d1 := selected_dimensions (source := source) H.fields
    have d2 := selected_dimensions (source := source) fields
    have n1 := H.zeroSection.1
    have k1 := H.zeroSection.2.1
    have n2 := sec.1
    have k2 := sec.2.1
    rw [same] at n1 k1
    omega
  obtain ⟨gchron,_,_,gprimitive⟩ := starts.resolve_left (fun ⟨eq,_,_⟩ => gne eq)
  obtain ⟨q,qstart,qchron,qins,lowerOrd,trans,lowerFree⟩ := g.actual_section_pair H.zeroSection sec gchron gprimitive
  have oldfield : Z.SelectedFields H.lower (C.clock ∘ ref ∘ a) := by
    change Z.SelectedFields H.lower (C.index ∘ a)
    rw [← selection]
    exact H.fields
  have newfield : J.SelectedFields D (ref ∘ a) := by rwa [eq] at fields
  have sameOrd := selected_passive_ordinary (source := source) oldfield newfield C.retention q chron.2.1 qchron.2.1
  have sameSlot := selected_literal_slots (source := source) oldfield newfield C.retention q chron.count qchron.count
  obtain ⟨E',C',t,ht,hit,ret,clockId,clock,endFields,changes,map,input,pos,free,stages⟩ :=
    C.replay_selected_matched hits a ha oldfield newfield q qstart (qins.1.trans ins.1) (qins.2.1.trans ins.2.1) sameOrd sameSlot
  refine ⟨⟨H,axis,G,D,sec,g,starts,a,ha,selection,newfield,E',C',t,ht,hit,clockId,clock,?_,?_,trans,?_,endFields,
    changes,map,input,pos,?_,?_,?_,?_,free,stages,?_,?_,ins.1,ins.2.1⟩⟩
  · have eq := clock
    unfold Segment.index at eq
    rw [clockId] at eq
    exact eq
  · rw [ret]
    exact lowerOrd
  · rw [ret]
    exact lowerFree
  · rw [ret]
    exact qins.1.trans ins.1
  · rw [ret]
    exact qins.2.1.trans ins.2.1
  · rw [ret]
    exact sameOrd
  · rw [ret]
    exact sameSlot
  · intro i
    exact (width i).trans (congrArg w (congrFun (congrArg (C.clock ∘ ·) eq) i))
  · simpa only [eq,Function.comp_apply,ref,Segment.index] using parent

#print axioms projected.physical_member_replay

namespace PromotionCall

variable {origin : RootCertificate P A} (Q : PromotionCall origin)
  {J E : Endpoint origin.prepared} (C : Segment Q.Z J E)

/-- The physical member of the negligible-center promotion. -/
abbrev PhysicalMemberReplay
    (Start : ∀ {U V : Endpoint origin.prepared}, Retention U V → Prop := fun p => p.LiteralStart id) :=
  ProjectedPhysicalMemberWith C Start Q.i Q.r Q.j Q.multiple Q.clock Q.w

/-- Reconstruct the physical member at the completed promotion hits. -/
theorem physical_member_replay (literal : C.retention.LiteralStart C.clock) (hits : C.Hits) (added : Q.Z.n+Q.Z.k < J.n+J.k) :
    Nonempty (Q.PhysicalMemberReplay C) :=
  Q.center.1.physical_member_replay C (by have := Q.large; omega) literal hits added

#print axioms physical_member_replay

end PromotionCall

end Hilbert16.CleanRoom.InductionCases
