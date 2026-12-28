import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.PromotionPairedPhysicalReference
import Hilbert16.CleanRoom.Tools.PromotionPhysicalPoints
import Hilbert16.CleanRoom.Tools.PromotionRetainedParent
import Hilbert16.CleanRoom.Tools.PromotionSelectedPhysicalSection
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.TrackedRegime
/-! # The completed active records at the physical reference

The parent of the active zero section is reanchored on the same
completed reference records, with the one transverse coordinate
set to its prescribed physical value. Both immediate zero sections
retain their calculated fields and selected anchors. Source:
`05-elimination.tex:383–401,636–649,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {W J Z I : Endpoint source} (p : Retention Z I) {s : ℕ → ℕ}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- The selected active records give actual old and refined physical
parents on the same clock, before the next numerical promotion.
Their zero sections have exactly the selected reference anchors of
the given original and active lower charts. -/
theorem completed_physical_parent_receipt_on_clock (chron : p.chronological s)
    (primitive : ∃ (g : Retention Z.first I.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g)
    (sect : SectionOf W J) (pick : J.Earlier Z) (tail : List Instruction)
    (steps : Z.instructions = J.instructions ++ tail) (only : ∀ i ∈ tail, i = .select)
    (reference : ℕ → ℕ) (href : StrictMono reference)
    {w : ℕ → ℝ} (small : Tendsto w atTop (𝓝 0)) :
    ∃ (U : Endpoint source) (v : ℕ → ℕ)
      (B : PacketRegimeWitness W.field.core) (H : StageHistory source W.slots B)
      (C : PacketRegimeWitness U.field.core) (G : StageHistory source U.slots C)
      (S : Segment W W H.endpoint) (R : Segment U U G.endpoint)
      (E D : Endpoint source) (se : SectionOf H.endpoint E) (sd : SectionOf G.endpoint D)
      (q : Retention H.endpoint G.endpoint),
      StrictMono v ∧ (∃ a : ℕ → ℕ, StrictMono a ∧ v = reference ∘ a) ∧ Z.SelectedFields E (s ∘ v) ∧ I.SelectedFields D v ∧
      S.Plain ∧ R.Plain ∧ S.changes = [.select,.select,.adjust] ∧ R.changes = [.select,.select,.adjust] ∧
      W.inputAt H.endpoint S.earlier = id ∧ U.inputAt G.endpoint R.earlier = id ∧
      W.indexAt H.endpoint S.earlier = W.indexAt Z (sect.2.2.2.1.trans pick) ∘ s ∘ v ∧
      q.LiteralStart id ∧ p.sameInsertion q ∧
      (q.ordinary (Fin.cast se.1.symm (Fin.last E.n))).val = D.n ∧
      (∀ a, H.endpoint.anchors.point a se.transverseIndex = w (s (v a))) ∧
      (∀ a, G.endpoint.anchors.point a sd.transverseIndex = w (s (v a))) ∧
      (∀ a, B.point a = Function.update (W.inputAt Z (sect.2.2.2.1.trans pick) (Z.anchors.point (s (v a)))) sect.transverseIndex (w (s (v a)))) ∧
      ∃ (K : Endpoint source) (before : K.Earlier I) (sec : SectionOf U K)
        (rest : List Instruction), I.instructions = K.instructions ++ rest ∧ (∀ i ∈ rest, i = .select) ∧
        U.indexAt G.endpoint R.earlier = U.indexAt I (sec.2.2.2.1.trans before) ∘ v ∧
        ∀ a, C.point a = Function.update (U.inputAt I (sec.2.2.2.1.trans before) (I.anchors.point (v a))) sec.transverseIndex (w (s (v a))) := by
  obtain ⟨U,K,before,g,t,sec,start,gchron,gprimitive,ins,pos,clock,maps,rest,restSteps,restOnly⟩ :=
    p.matched_parent_before_section chron primitive sect pick tail steps only
  let u := W.indexAt Z (sect.2.2.2.1.trans pick) ∘ s ∘ reference
  let v := U.indexAt I (sec.2.2.2.1.trans before) ∘ reference
  have hu : StrictMono u := (Endpoint.indexAt_strictMono (sect.2.2.2.1.trans pick)).comp (chron.1.1.comp href)
  have hv : StrictMono v := (Endpoint.indexAt_strictMono (sec.2.2.2.1.trans before)).comp href
  let j := Fin.cast sect.1.symm (Fin.last J.n)
  let z := w ∘ s ∘ reference
  have clock' : ∀ᶠ i in atTop, t (v i) = u i := href.tendsto_atTop.eventually clock
  have small' : Tendsto z atTop (𝓝 (W.b j)) := by
    rw [sect.zero_parent_base,Pi.zero_apply]
    exact small.comp (chron.1.1.comp href).tendsto_atTop
  obtain ⟨newTrack,oldTrack,newInside,oldInside,pr,newFree,oldFree⟩ :=
    g.matched_ordinary_physical_points gchron.1 hu hv clock' j small'
  obtain ⟨a,BA,CA,H,G,S,R,q,ha,oldPoints,newPoints,Sp,Rp,Ssteps,Rsteps,Sinput,Rinput,Sidx,Ridx,starts,ret⟩ :=
    g.paired_physical_reference gchron gprimitive hu hv clock' newTrack oldTrack newInside oldInside pr
      (Eventually.of_forall newFree) (Eventually.of_forall oldFree)
  let a' := reference ∘ a
  have ha' : StrictMono a' := href.comp ha
  have oldTime : W.indexAt H.endpoint S.earlier = W.indexAt Z (sect.2.2.2.1.trans pick) ∘ (s ∘ a') := Sidx
  have oldPoint (i : ℕ) : BA.point i = Function.update (W.anchors.point (W.indexAt Z (sect.2.2.2.1.trans pick) ((s ∘ a') i))) sect.transverseIndex (w ((s ∘ a') i)) := congrFun oldPoints i
  obtain ⟨E,se,efields,height⟩ := sect.selected_physical_section pick tail steps only BA H S (s ∘ a') (chron.1.1.comp ha') w oldTime oldPoint
  have index : Fin.castAdd U.k (g.ordinary j) = sec.transverseIndex := Fin.ext pos
  have newPoint (i : ℕ) : CA.point i = Function.update (U.anchors.point (v (a i))) sec.transverseIndex (z (a i)) := by
    have e := congrFun newPoints i
    change CA.point i = Function.update (U.anchors.point (v (a i))) (Fin.castAdd U.k (g.ordinary j)) (z (a i)) at e
    rwa [index] at e
  have newTime : U.indexAt G.endpoint R.earlier = U.indexAt I (sec.2.2.2.1.trans before) ∘ a' := Ridx
  have newPoint' (i : ℕ) : CA.point i = Function.update (U.anchors.point (U.indexAt I (sec.2.2.2.1.trans before) (a' i))) sec.transverseIndex ((w ∘ s) (a' i)) := newPoint i
  obtain ⟨D,sd,dfields,height'⟩ := sec.selected_physical_section before rest restSteps restOnly CA G R a' ha' (w ∘ s) newTime newPoint'
  have ret' : p.sameInsertion q := ⟨ret.1.trans ins.1,ret.2.1.trans ins.2.1,ret.2.2.1,ret.2.2.2.trans ins.2.2.2⟩
  have edim : E.n = J.n := by
    have h := se.1
    have f := sect.1
    change W.n = E.n+1 at h
    omega
  have ddim : D.n = K.n := by
    have h := sd.1
    have f := sec.1
    change U.n = D.n+1 at h
    omega
  have newPos : (q.ordinary (Fin.cast se.1.symm (Fin.last E.n))).val = D.n := by
    have oldOrd : q.Passive := ret.2.2.1
    change (q.ordinary _).val = D.n
    rw [oldOrd.1,ddim]
    have read := gchron.2.1.1 j
    change (g.ordinary j).val = U.n-W.n+J.n at read
    change U.n-W.n+E.n = K.n
    rw [edim,← read,pos]
  refine ⟨U,a',BA,H,CA,G,S,R,E,D,se,sd,q,ha',⟨a,ha,rfl⟩,efields,dfields,Sp,Rp,Ssteps,Rsteps,Sinput,Rinput,oldTime,starts,ret',newPos,height,height',?_,K,before,sec,rest,restSteps,restOnly,newTime,?_⟩
  · intro i
    exact (oldPoint i).trans (sect.physical_reference_update pick tail steps only w ((s ∘ a') i))
  · intro i
    exact (newPoint' i).trans (sec.physical_reference_update before rest restSteps restOnly (w ∘ s) (a' i))

/-- The synchronized references with their immediate zero sections. -/
theorem completed_physical_parent_on_clock (chron : p.chronological s)
    (primitive : ∃ (g : Retention Z.first I.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g)
    (sect : SectionOf W J) (pick : J.Earlier Z) (tail : List Instruction)
    (steps : Z.instructions = J.instructions ++ tail) (only : ∀ i ∈ tail, i = .select)
    (reference : ℕ → ℕ) (href : StrictMono reference)
    {w : ℕ → ℝ} (small : Tendsto w atTop (𝓝 0)) :
    ∃ (U : Endpoint source) (v : ℕ → ℕ)
      (B : PacketRegimeWitness W.field.core) (H : StageHistory source W.slots B)
      (C : PacketRegimeWitness U.field.core) (G : StageHistory source U.slots C)
      (S : Segment W W H.endpoint) (R : Segment U U G.endpoint)
      (E D : Endpoint source) (se : SectionOf H.endpoint E) (sd : SectionOf G.endpoint D)
      (q : Retention H.endpoint G.endpoint),
      StrictMono v ∧ (∃ a : ℕ → ℕ, StrictMono a ∧ v = reference ∘ a) ∧ Z.SelectedFields E (s ∘ v) ∧ I.SelectedFields D v ∧
      S.Plain ∧ R.Plain ∧ S.changes = [.select,.select,.adjust] ∧ R.changes = [.select,.select,.adjust] ∧
      W.inputAt H.endpoint S.earlier = id ∧ U.inputAt G.endpoint R.earlier = id ∧
      W.indexAt H.endpoint S.earlier = W.indexAt Z (sect.2.2.2.1.trans pick) ∘ s ∘ v ∧
      q.Starts id ∧ p.sameInsertion q ∧
      (q.ordinary (Fin.cast se.1.symm (Fin.last E.n))).val = D.n ∧
      (∀ a, H.endpoint.anchors.point a se.transverseIndex = w (s (v a))) ∧
      ∀ a, G.endpoint.anchors.point a sd.transverseIndex = w (s (v a)) := by
  obtain ⟨U,v,B,H,C,G,S,R,E,D,se,sd,q,hv,chosen,oldFields,newFields,Sp,Rp,Ssteps,Rsteps,Sinput,Rinput,index,start,ins,pos,width,height,_,_⟩ :=
    p.completed_physical_parent_receipt_on_clock chron primitive sect pick tail steps only reference href small
  exact ⟨U,v,B,H,C,G,S,R,E,D,se,sd,q,hv,chosen,oldFields,newFields,Sp,Rp,Ssteps,Rsteps,Sinput,Rinput,index,start.starts,ins,pos,width,height⟩

#print axioms completed_physical_parent_receipt_on_clock
#print axioms completed_physical_parent_on_clock

end Hilbert16.CleanRoom.Retention
