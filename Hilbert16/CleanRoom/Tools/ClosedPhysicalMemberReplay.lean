import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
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
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ClosedCount
import Hilbert16.CleanRoom.Tools.ClosedMatchedSections
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedPhysicalCenter
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ComposedStartClosed
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalCenter
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.PromotionPhysicalMemberReplay
import Hilbert16.CleanRoom.Tools.PromotionSelectedMemberSegment
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.VisibleChart
/-! # The selected lower member over a closed start

A start of the center chart which pairs the parents before the center sections
by strict closed comparisons, without quiet stores, carries the physical center
on the completed hits of the member. The zero sections of the physical parents
are compared by a strict closed comparison on the identity clock, and the lower
suffix of the member is replayed after it.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:383–401,636–673,838–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A strict closed start on the identity clock between charts with the same
number of names. -/
def Retention.ClosedQuietStart {U V : Endpoint source} (g : Retention U V) : Prop :=
  g.Closed id ∧ g.NoQuietStores ∧ U.d = V.d

namespace InductionCases

variable {X Z J E : Endpoint source} {i : Fin (X.d+1)} {r : ℕ} {j : Fin (Z.d+1)} {l : ℕ}
  {oldClock : ℕ → ℕ} {w : ℕ → ℝ} (C : Segment Z J E)

private theorem selected_dimensions' {U V : Endpoint source} {t : ℕ → ℕ}
    (h : U.SelectedFields V t) : U.n = V.n ∧ U.k = V.k := by
  obtain ⟨_,_,rfl,_,_,_⟩ := h
  exact ⟨rfl,rfl⟩

private theorem selected_passive_ordinary' {X X' I I' : Endpoint source}
    {s t : ℕ → ℕ} (Xsel : X.SelectedFields X' s) (Isel : I.SelectedFields I' t)
    (p : Retention X I) (q : Retention X' I') (hp : p.Passive) (hq : q.Passive) :
    HEq q.ordinary p.ordinary := by
  obtain ⟨_,_,rfl,_,_,_⟩ := Xsel
  obtain ⟨_,_,rfl,_,_,_⟩ := Isel
  apply heq_of_eq
  ext j
  exact (hq.1 j).trans (hp.1 j).symm

private theorem selected_slots' {X I X' I' : Endpoint source}
    {s t : ℕ → ℕ} (physical : X.SelectedFields X' s) (chart : I.SelectedFields I' t)
    (p : Retention X I) (q : Retention X' I') (oldCount : X.d = I.d)
    (newCount : X'.d = I'.d) : HEq q.slot p.slot := by
  obtain ⟨_, _, rfl, _, _, _⟩ := physical
  obtain ⟨_, _, rfl, _, _, _⟩ := chart
  apply heq_of_eq
  ext i
  exact congrArg Fin.val ((q.slot_eq_cast newCount i).trans (p.slot_eq_cast oldCount i).symm)

private theorem heq_map_val {a a' c c' : ℕ} {f : Fin a ↪o Fin c} {g : Fin a' ↪o Fin c'}
    (ha : a' = a) (hc : c' = c) (h : HEq f g) (x : Fin a) :
    (g (Fin.cast ha.symm x)).val = (f x).val := by
  subst ha
  subst hc
  cases h
  rfl

/-- The selected measured member whose ambient comparison is a strict closed
start on the identity clock. -/
abbrev ClosedPhysicalMember (i : Fin (X.d+1)) (r : ℕ) (j : Fin (Z.d+1)) (l : ℕ)
    (oldClock : ℕ → ℕ) (w : ℕ → ℝ) :=
  ProjectedPhysicalMemberWith C (fun g => g.ClosedQuietStart) i r j l oldClock w

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5500000 in
/-- Reconstruct the physical ambient and the selected lower member at the
completed hits of a member whose start pairs the parents before the center
sections by strict closed comparisons. -/
theorem projected.closed_physical_member_replay
    (projection : projected X i r Z j l oldClock w) (positive : 0 < r)
    (closed : C.retention.Closed C.clock) (quiet : C.retention.NoQuietStores)
    (parents : C.retention.SectionParents C.clock) (hits : C.Hits) :
    Nonempty (ClosedPhysicalMember C i r j l oldClock w) := by
  let ref := J.indexAt E C.earlier
  have href : StrictMono ref := Endpoint.indexAt_strictMono C.earlier
  obtain ⟨H,v,G,D,sec,g,axis,hv,⟨a,ha,eq⟩,time,fields,gclosed,ins,pos,width,names,hit,parent⟩ :=
    projection.closed_physical_reference positive C.retention closed.strictMono parents ref href
  have selection : H.selection = C.index ∘ a := (time.trans (congrArg (C.clock ∘ ·) eq)).trans rfl
  obtain ⟨q,qclosed,qins,lowerCount,_⟩ := gclosed.section_pair names hit H.zeroSection sec
  have oldfield : Z.SelectedFields H.lower (C.clock ∘ ref ∘ a) := by
    change Z.SelectedFields H.lower (C.index ∘ a)
    rw [← selection]
    exact H.fields
  have newfield : J.SelectedFields D (ref ∘ a) := by rwa [eq] at fields
  have count : Z.d = J.d := closed.count quiet
  have gpass : g.Passive := gclosed.passive
  have qpass : q.Passive := qins.2.2.1
  have sameOrd := selected_passive_ordinary' (source := source) oldfield newfield C.retention q closed.passive qpass
  have sameSlot := selected_slots' (source := source) oldfield newfield C.retention q count lowerCount
  obtain ⟨E',C',t,ht,hit',ret,clockId,clock,endFields,changes,map,input,posn,free,stages⟩ :=
    C.replay_selected_matched hits a ha oldfield newfield q qclosed.starts (qins.1.trans ins.1)
      (qins.2.1.trans ins.2.1) sameOrd sameSlot
  have dimOld := H.zeroSection.1
  have dimNew := sec.1
  have lowerOrd : ∀ x : Fin H.lower.n,
      (g.ordinary (Fin.cast H.zeroSection.1.symm x.castSucc)).val = (q.ordinary x).val := by
    intro x
    rw [gpass.1, qpass.1]
    change G.n - H.ambient.n + x.val = D.n - H.lower.n + x.val
    omega
  have lowerFree : ∀ x : Fin H.lower.k,
      (g.free (Fin.cast H.zeroSection.2.1.symm x)).val = (q.free x).val :=
    heq_map_val H.zeroSection.2.1 sec.2.1 qins.2.1
  refine ⟨⟨H,axis,G,D,sec,g,⟨gclosed,g.noQuietStores_of_count names,names⟩,a,ha,selection,newfield,E',C',t,ht,
    hit',clockId,clock,?_,?_,pos,?_,endFields,changes,map,input,posn,?_,?_,?_,?_,free,stages,?_,?_,ins.1,ins.2.1⟩⟩
  · have e := clock
    unfold Segment.index at e
    rw [clockId] at e
    exact e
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
  · intro x
    exact (width x).trans (congrArg w (congrFun (congrArg (C.clock ∘ ·) eq) x))
  · simpa only [eq,Function.comp_apply,ref,Segment.index] using parent

#print axioms projected.closed_physical_member_replay

namespace PromotionCall

variable {origin : RootCertificate P A} (Q : PromotionCall origin)
  {J E : Endpoint origin.prepared} (C : Segment Q.Z J E)

/-- The physical member of the negligible-center promotion over a closed
start. -/
abbrev ClosedMemberReplay := Q.PhysicalMemberReplay C (fun g => g.ClosedQuietStart)

/-- Reconstruct the physical member over a closed start at the completed
promotion hits. -/
theorem closed_member_replay (closed : C.retention.Closed C.clock) (quiet : C.retention.NoQuietStores)
    (parents : C.retention.SectionParents C.clock) (hits : C.Hits) :
    Nonempty (Q.ClosedMemberReplay C) :=
  Q.center.1.closed_physical_member_replay C (by have := Q.large; omega) closed quiet parents hits

#print axioms closed_member_replay

end PromotionCall

end InductionCases

end Hilbert16.CleanRoom
