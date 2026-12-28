import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectAdjustment
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ClosedPhysicalReference
import Hilbert16.CleanRoom.Tools.ClosedSectionParent
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CoarseLeadingSelection
import Hilbert16.CleanRoom.Tools.PhysicalReanchor
import Hilbert16.CleanRoom.Tools.ProjectedAxisData
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalCenter
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalReference
import Hilbert16.CleanRoom.Tools.ProjectedRetestedPhysicalReference
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.PromotionPhysicalPoints
import Hilbert16.CleanRoom.Tools.PromotionSelectedPhysicalSection
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RestrictionAxis
import Hilbert16.CleanRoom.Tools.SelectedFieldsComposition
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.Tools.StoredCenterStart
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.TrackedRegime
/-! # The physical center over a closed start of the center chart

A start of the center chart which pairs the parent before every center section
with a parent before a zero section of its own, by a closed comparison, carries
the physical center: the two parents are reanchored on one clock at the
prescribed transverse value, and the comparison of the moved parents is closed
on the identity clock. A block which retests the stages of the center pays the
pairing. Source: `04-calculus.tex:1107–1144`,
`05-elimination.tex:233–245,383–401,636–649,710–748,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Retention

/-- The parents before the center sections of the old chart are paired with
parents before zero sections of the new chart by closed stage comparisons, and
the new chart is that section followed by selections. -/
def SectionParents {Z I : Endpoint source} (p : Retention Z I) (s : ℕ → ℕ) : Prop :=
  ∀ {W J : Endpoint source} (sect : SectionOf W J) (pick : J.Earlier Z) (tail : List Instruction),
    Z.instructions = J.instructions ++ tail → (∀ i ∈ tail, i = .select) →
    ∃ (U K : Endpoint source) (before : K.Earlier I) (g : Retention W U) (t : ℕ → ℕ)
      (sec : SectionOf U K), g.SameStage t ∧ g.Closed t ∧ W.d = U.d ∧ p.sameInsertion g ∧
      (g.ordinary (Fin.cast sect.1.symm (Fin.last J.n))).val = K.n ∧
      (∀ᶠ a in atTop, t (U.indexAt I (sec.2.2.2.1.trans before) a) =
        W.indexAt Z (sect.2.2.2.1.trans pick) (s a)) ∧
      ∃ rest : List Instruction, I.instructions = K.instructions ++ rest ∧ ∀ i ∈ rest, i = .select

end Retention

/-- A closed block which retests its stages pairs the parents before the
center sections. -/
theorem Segment.RetestsStagesPlain.sectionParents {Z I V : Endpoint source} {B : Segment Z I V}
    (stages : B.RetestsStagesPlain) (closed : B.retention.Closed B.clock) :
    B.retention.SectionParents B.clock :=
  fun sect pick tail steps only => stages.section_parent closed sect pick tail steps only

namespace Endpoint

/-- Physical points which track a chart along a strictly increasing clock and
keep its old free inputs give a legal selection and adjustment of the chart. -/
theorem physical_reanchor_along (W : Endpoint source) {u : ℕ → ℕ} (hu : StrictMono u)
    {x : ℕ → Space (W.n+W.k)} (track : Tracks W.anchors.point W.b x u)
    (inside : ∀ᶠ i in atTop, x i ∈ W.field.core.realDomain)
    (fixed : ∀ᶠ i in atTop, ∀ j, x i (Fin.natAdd W.n (W.oldFree j)) =
      W.anchors.point (u i) (Fin.natAdd W.n (W.oldFree j))) :
    ∃ (s : ℕ → ℕ) (B' : PacketRegimeWitness W.field.core)
      (H' : StageHistory source W.slots B') (S : Segment W W H'.endpoint),
      StrictMono s ∧ S.Plain ∧ S.changes = [.select,.select,.adjust] ∧
      B'.point = x ∘ s ∧ W.inputAt H'.endpoint S.earlier = id ∧
      W.indexAt H'.endpoint S.earlier = u ∘ s := by
  let G := W.history.subsequence u hu
  have tr : Tracks G.endpoint.anchors.point W.b x id := by
    refine ⟨tendsto_id,track.2.1,?_⟩
    intro ε hε
    exact track.2.2 ε hε
  obtain ⟨s,B',H',S,hs,points,_,changes,index,input,_,_⟩ :=
    G.select_adjustment_path tr (Eventually.of_forall fun _ => True.intro) inside fixed
  let Q : Segment W W G.endpoint := Segment.selectPrefix W u hu
  let V : Segment W W H'.endpoint := Q.extend S
  refine ⟨s,B',H',V,hs,⟨rfl,rfl⟩,?_,points,?_,?_⟩
  · change (Q.extend S).changes = _
    rw [Segment.extend_changes,changes]
    rfl
  · change W.inputAt H'.endpoint (Q.earlier.trans S.earlier) = id
    have read : W.inputAt G.endpoint Q.earlier = id := W.history.subsequence_inputAt u hu Q.earlier
    rw [Endpoint.inputAt_trans Q.earlier S.earlier,input,read]
    rfl
  · change W.indexAt H'.endpoint (Q.earlier.trans S.earlier) = u ∘ s
    have read : W.indexAt G.endpoint Q.earlier = u := W.history.subsequence_indexAt u hu Q.earlier
    rw [Endpoint.indexAt_trans Q.earlier S.earlier,index,read]

end Endpoint

namespace Retention

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- The physical parents when the paired parent is the parent itself: one
parent is reanchored, and both zero sections are read from it. -/
theorem identity_physical_parent_receipt {W J Z I K : Endpoint source} (p : Retention Z I)
    {s : ℕ → ℕ} (hs : StrictMono s)
    (sect : SectionOf W J) (pick : J.Earlier Z) (tail : List Instruction)
    (steps : Z.instructions = J.instructions ++ tail) (only : ∀ i ∈ tail, i = .select)
    (before : K.Earlier I) (sec : SectionOf W K) (ins : p.sameInsertion (Retention.identity W))
    (clock : ∀ᶠ a in atTop, W.indexAt I (sec.2.2.2.1.trans before) a =
      W.indexAt Z (sect.2.2.2.1.trans pick) (s a))
    (rest : List Instruction) (restSteps : I.instructions = K.instructions ++ rest)
    (restOnly : ∀ i ∈ rest, i = .select)
    (reference : ℕ → ℕ) (href : StrictMono reference) {w : ℕ → ℝ} (small : Tendsto w atTop (𝓝 0)) :
    ∃ (v : ℕ → ℕ)
      (B : PacketRegimeWitness W.field.core) (H : StageHistory source W.slots B)
      (C : PacketRegimeWitness W.field.core) (G : StageHistory source W.slots C)
      (S : Segment W W H.endpoint) (R : Segment W W G.endpoint)
      (E D : Endpoint source) (se : SectionOf H.endpoint E) (sd : SectionOf G.endpoint D)
      (q : Retention H.endpoint G.endpoint),
      StrictMono v ∧ (∃ a : ℕ → ℕ, StrictMono a ∧ v = reference ∘ a) ∧ Z.SelectedFields E (s ∘ v) ∧
      I.SelectedFields D v ∧
      S.Plain ∧ R.Plain ∧ S.changes = [.select,.select,.adjust] ∧ R.changes = [.select,.select,.adjust] ∧
      W.inputAt H.endpoint S.earlier = id ∧ W.inputAt G.endpoint R.earlier = id ∧
      W.indexAt H.endpoint S.earlier = W.indexAt Z (sect.2.2.2.1.trans pick) ∘ s ∘ v ∧
      q.Closed id ∧ p.sameInsertion q ∧
      (q.ordinary (Fin.cast se.1.symm (Fin.last E.n))).val = D.n ∧
      (∀ a, H.endpoint.anchors.point a se.transverseIndex = w (s (v a))) ∧
      (∀ a, G.endpoint.anchors.point a sd.transverseIndex = w (s (v a))) ∧
      (∀ a, B.point a = Function.update (W.inputAt Z (sect.2.2.2.1.trans pick)
        (Z.anchors.point (s (v a)))) sect.transverseIndex (w (s (v a)))) ∧
      W.indexAt G.endpoint R.earlier = W.indexAt I (sec.2.2.2.1.trans before) ∘ v ∧
      (∀ a, C.point a = Function.update (W.inputAt I (sec.2.2.2.1.trans before)
        (I.anchors.point (v a))) sec.transverseIndex (w (s (v a)))) ∧
      ∀ a, q.project (C.point a) = B.point a := by
  obtain ⟨N,good⟩ := eventually_atTop.mp (href.tendsto_atTop.eventually clock)
  let r := reference ∘ (· + N)
  have hN : StrictMono (· + N : ℕ → ℕ) := fun _ _ h => Nat.add_lt_add_right h N
  have hr : StrictMono r := href.comp hN
  let h := sect.2.2.2.1.trans pick
  let u := W.indexAt Z h ∘ s ∘ r
  have hu : StrictMono u := (Endpoint.indexAt_strictMono h).comp (hs.comp hr)
  have clockAll : ∀ i, W.indexAt I (sec.2.2.2.1.trans before) (r i) = u i :=
    fun i => good (i+N) (Nat.le_add_left _ _)
  let j := Fin.cast sect.1.symm (Fin.last J.n)
  have small' : Tendsto (w ∘ s ∘ r) atTop (𝓝 (W.b j)) := by
    rw [sect.zero_parent_base,Pi.zero_apply]
    exact small.comp (hs.comp hr).tendsto_atTop
  obtain ⟨newTrack,_,newInside,_,_,newFree,_⟩ :=
    (Retention.identity W).matched_ordinary_physical_points (identity_sameStage W) hu hu
      (Eventually.of_forall fun _ => rfl) j small'
  obtain ⟨a,BA,H,S,ha,Sp,Ssteps,oldPoints,Sinput,Sidx⟩ :=
    Endpoint.physical_reanchor_along W hu newTrack newInside
      (Eventually.of_forall fun i l => congrFun (newFree i) (W.oldFree l))
  let a' := r ∘ a
  have ha' : StrictMono a' := hr.comp ha
  have oldTime : W.indexAt H.endpoint S.earlier = W.indexAt Z h ∘ (s ∘ a') := Sidx
  have oldPoint (i : ℕ) : BA.point i = Function.update (W.anchors.point (W.indexAt Z h ((s ∘ a') i)))
      sect.transverseIndex (w ((s ∘ a') i)) := congrFun oldPoints i
  obtain ⟨E,se,efields,height⟩ :=
    sect.selected_physical_section pick tail steps only BA H S (s ∘ a') (hs.comp ha') w oldTime oldPoint
  have newTime : W.indexAt H.endpoint S.earlier = W.indexAt I (sec.2.2.2.1.trans before) ∘ a' := by
    rw [Sidx]
    funext i
    exact (clockAll (a i)).symm
  have dimJK : J.n = K.n := by
    have h1 := sect.1
    have h2 := sec.1
    omega
  have index : sect.transverseIndex = sec.transverseIndex := Fin.ext (by
    change J.n = K.n
    exact dimJK)
  have newPoint' (i : ℕ) : BA.point i = Function.update (W.anchors.point
      (W.indexAt I (sec.2.2.2.1.trans before) (a' i))) sec.transverseIndex ((w ∘ s) (a' i)) := by
    rw [oldPoint i,index]
    change Function.update (W.anchors.point (u (a i))) sec.transverseIndex (w (s (a' i))) =
      Function.update (W.anchors.point (W.indexAt I (sec.2.2.2.1.trans before) (r (a i))))
        sec.transverseIndex (w (s (a' i)))
    rw [clockAll (a i)]
  obtain ⟨D,sd,dfields,height'⟩ :=
    sec.selected_physical_section before rest restSteps restOnly BA H S a' ha' (w ∘ s) newTime newPoint'
  have same := identity_sameInsertion_earlier S.earlier
  have ret : p.sameInsertion (Retention.identity H.endpoint) :=
    ⟨same.1.symm.trans ins.1,same.2.1.symm.trans ins.2.1,identity_passive _,
      (Nat.sub_self _).trans ((Nat.sub_self _).symm.trans ins.2.2.2)⟩
  have edim : E.n = J.n := by
    have h1 := se.1
    have f := sect.1
    change W.n = E.n+1 at h1
    omega
  have ddim : D.n = K.n := by
    have h1 := sd.1
    have f := sec.1
    change W.n = D.n+1 at h1
    omega
  have newPos : ((Retention.identity H.endpoint).ordinary (Fin.cast se.1.symm (Fin.last E.n))).val = D.n := by
    change E.n = D.n
    omega
  refine ⟨a',BA,H,BA,H,S,S,E,D,se,sd,Retention.identity H.endpoint,ha',
    ⟨(· + N) ∘ a,hN.comp ha,rfl⟩,efields,dfields,Sp,Sp,Ssteps,Ssteps,
    Sinput,Sinput,oldTime,.unchanged _,ret,newPos,height,height',?_,newTime,?_,
    fun _ => Retention.identity_project _ _⟩
  · intro i
    exact (oldPoint i).trans (sect.physical_reference_update pick tail steps only w ((s ∘ a') i))
  · intro i
    exact (newPoint' i).trans (sec.physical_reference_update before rest restSteps restOnly (w ∘ s) (a' i))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The physical parents for a paired parent of either kind. -/
theorem closed_parent_receipt {W J Z I U K : Endpoint source} (p : Retention Z I)
    {s : ℕ → ℕ} (hs : StrictMono s)
    (sect : SectionOf W J) (pick : J.Earlier Z) (tail : List Instruction)
    (steps : Z.instructions = J.instructions ++ tail) (only : ∀ i ∈ tail, i = .select)
    (before : K.Earlier I) (g : Retention W U) {t : ℕ → ℕ} (sec : SectionOf U K)
    (closed : g.Closed t) (names : W.d = U.d) (ins : p.sameInsertion g)
    (pos : (g.ordinary (Fin.cast sect.1.symm (Fin.last J.n))).val = K.n)
    (clock : ∀ᶠ a in atTop, t (U.indexAt I (sec.2.2.2.1.trans before) a) =
      W.indexAt Z (sect.2.2.2.1.trans pick) (s a))
    (rest : List Instruction) (restSteps : I.instructions = K.instructions ++ rest)
    (restOnly : ∀ i ∈ rest, i = .select)
    (reference : ℕ → ℕ) (href : StrictMono reference) {w : ℕ → ℝ} (small : Tendsto w atTop (𝓝 0)) :
    ∃ (v : ℕ → ℕ)
      (B : PacketRegimeWitness W.field.core) (H : StageHistory source W.slots B)
      (C : PacketRegimeWitness U.field.core) (G : StageHistory source U.slots C)
      (S : Segment W W H.endpoint) (R : Segment U U G.endpoint)
      (E D : Endpoint source) (se : SectionOf H.endpoint E) (sd : SectionOf G.endpoint D)
      (q : Retention H.endpoint G.endpoint),
      StrictMono v ∧ (∃ a : ℕ → ℕ, StrictMono a ∧ v = reference ∘ a) ∧ Z.SelectedFields E (s ∘ v) ∧
      I.SelectedFields D v ∧
      S.Plain ∧ R.Plain ∧ S.changes = [.select,.select,.adjust] ∧ R.changes = [.select,.select,.adjust] ∧
      W.inputAt H.endpoint S.earlier = id ∧ U.inputAt G.endpoint R.earlier = id ∧
      W.indexAt H.endpoint S.earlier = W.indexAt Z (sect.2.2.2.1.trans pick) ∘ s ∘ v ∧
      q.Closed id ∧ p.sameInsertion q ∧
      (q.ordinary (Fin.cast se.1.symm (Fin.last E.n))).val = D.n ∧
      (∀ a, H.endpoint.anchors.point a se.transverseIndex = w (s (v a))) ∧
      (∀ a, G.endpoint.anchors.point a sd.transverseIndex = w (s (v a))) ∧
      (∀ a, B.point a = Function.update (W.inputAt Z (sect.2.2.2.1.trans pick)
        (Z.anchors.point (s (v a)))) sect.transverseIndex (w (s (v a)))) ∧
      U.indexAt G.endpoint R.earlier = U.indexAt I (sec.2.2.2.1.trans before) ∘ v ∧
      (∀ a, C.point a = Function.update (U.inputAt I (sec.2.2.2.1.trans before)
        (I.anchors.point (v a))) sec.transverseIndex (w (s (v a)))) ∧
      ∀ a, q.project (C.point a) = B.point a := by
  cases closed with
  | unchanged _ =>
    exact identity_physical_parent_receipt p hs sect pick tail steps only before sec ins clock rest
      restSteps restOnly reference href small
  | stage here pairs =>
    exact closed_physical_parent_receipt p hs sect pick tail steps only before g sec here pairs names ins pos
      clock rest restSteps restOnly reference href small

end Retention

namespace InductionCases

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A start of the center chart which pairs the parents before its sections
by closed comparisons carries the physical center on a selected reference
clock: the physical parent of the start is compared with the physical parent of
the center by a closed comparison on the identity clock.
Source: `05-elimination.tex:233–245,383–401,636–649,710–748,838–845`. -/
theorem projected.closed_physical_reference
    {X Z I : Endpoint source} {i : Fin (X.d+1)} {r : ℕ} {j : Fin (Z.d+1)} {l : ℕ}
    {clock : ℕ → ℕ} {w : ℕ → ℝ} (projection : projected X i r Z j l clock w)
    (positive : 0 < r) (p : Retention Z I) {s : ℕ → ℕ} (hs : StrictMono s)
    (parents : p.SectionParents s) (reference : ℕ → ℕ) (href : StrictMono reference) :
    ∃ (H : ProjectedPhysicalCenter X Z clock w) (v : ℕ → ℕ) (G D : Endpoint source)
      (sd : SectionOf G D) (g : Retention H.ambient G),
      H.HasAxis i r j l ∧ StrictMono v ∧ (∃ a : ℕ → ℕ, StrictMono a ∧ v = reference ∘ a) ∧
      H.selection = s ∘ v ∧ I.SelectedFields D v ∧ g.Closed id ∧ p.sameInsertion g ∧
      (g.ordinary (Fin.cast H.zeroSection.1.symm (Fin.last H.lower.n))).val = D.n ∧
      (∀ a, G.anchors.point a sd.transverseIndex = w (s (v a))) ∧ H.ambient.d = G.d ∧
      (∀ᶠ a in atTop, g.project (G.anchors.point a) = H.ambient.anchors.point a) ∧
      ∃ (U K : Endpoint source) (before : K.Earlier I) (sec : SectionOf U K)
        (R : Segment U U G) (tail : List Instruction),
        I.instructions = K.instructions ++ tail ∧ (∀ i ∈ tail, i = .select) ∧
        U.SameCalculatedFields G ∧ G.instructions = U.instructions ++ [.select,.select,.adjust] ∧
        HEq (U.inputAt G R.earlier) (id : Space (U.n+U.k) → Space (U.n+U.k)) ∧
        U.indexAt G R.earlier = U.indexAt I (sec.2.2.2.1.trans before) ∘ v ∧
        ∀ a, HEq (G.anchors.point a) (Function.update (U.inputAt I (sec.2.2.2.1.trans before)
          (I.anchors.point (v a))) sec.transverseIndex (w (s (v a)))) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,HY,_,_,_,_,_,_,_,_,_,HW,_,_,_,_,_,_,_,_,_,HJ,
    z,a,dim,start,step,pick,axisH,B,sect,Bp,Bst,tick,tail,x,track,physical,unchanged,exactHits⟩ :=
    projection.physical_reference_receipts positive
  let Y := HY.endpoint
  let W := HW.endpoint
  let J := HJ.endpoint
  let later := step.trans pick
  obtain ⟨tail,steps,only⟩ := tail
  have small : Tendsto w atTop (𝓝 0) := by
    obtain ⟨_,_,_,_,_,small,_⟩ := projection
    exact small
  obtain ⟨N,good⟩ := eventually_atTop.mp ((hs.comp href).tendsto_atTop.eventually exactHits)
  let shift (i : ℕ) := i+N
  have hshift : StrictMono shift := fun _ _ h => Nat.add_lt_add_right h _
  let u := reference ∘ shift
  have hu : StrictMono u := href.comp hshift
  obtain ⟨U,K,before,g₀,t₀,sec,_,gclosed,gnames,ins₀,pos₀,clk,rest,restSteps,restOnly⟩ :=
    parents sect pick tail steps only
  obtain ⟨v,BA,HA,BG,HG,S,R,E,D,se,sd,g,hv,chosen,oldFields,newFields,Sp,Rp,Ssteps,Rsteps,Sinput,Rinput,index,starts,ins,pos,width,height,
    oldPoint,newIndex,newPoint,hitAll⟩ :=
      Retention.closed_parent_receipt p hs sect pick tail steps only before g₀ sec gclosed gnames ins₀ pos₀ clk
        rest restSteps restOnly u hu small
  obtain ⟨k,hk,eq⟩ := chosen
  have selected : ∃ t : ℕ → ℕ, StrictMono t ∧ v = reference ∘ t := ⟨shift ∘ k,hshift.comp hk,eq⟩
  have exactPhysical (i : ℕ) : X.inputAt Y axisH.1 (Y.inputAt W start (x (s (v i)))) = X.anchors.point (clock (s (v i))) := by
    rw [eq]
    exact (good (shift (k i)) (Nat.le_add_left _ _)).2.2
  have trans : sect.transverseIndex = Fin.castAdd W.k (Fin.cast dim.symm (Fin.last a)) := by
    apply Fin.ext
    change J.n = a
    have h := sect.1
    change W.n = a+1 at dim
    change W.n = J.n+1 at h
    omega
  have points (i : ℕ) : BA.point i = x (s (v i)) := by
    rw [oldPoint,trans]
    funext j
    by_cases atAxis : j = Fin.castAdd W.k (Fin.cast dim.symm (Fin.last a))
    · subst j
      rw [Function.update_self,physical]
    · rw [Function.update_of_ne atAxis,unchanged (s (v i)) j atAxis]
  obtain ⟨C₀,C₀p,C₀h,_,_,C₀st⟩ := axis_segment axisH
  let C₁ := C₀.extend B
  let C := C₁.extend S
  have Cp : C.Plain := C₀p
  have C₁idx : C₁.index = X.indexAt Y axisH.1 ∘ Y.indexAt W start := by
    rw [Segment.extend_index,C₀p.index]
  have Cidx : C.index = clock ∘ (s ∘ v) := by
    rw [Segment.extend_index,C₁idx,index]
    funext i
    exact tick (s (v i))
  have Ch : C.Hits := Cp.hits (fun i => by
    rw [Segment.extend_input,Segment.extend_input,C₀p.input,Cidx]
    change X.inputAt Y axisH.1 (Y.inputAt W start (W.inputAt HA.endpoint S.earlier (BA.point i))) = X.anchors.point (clock (s (v i)))
    rw [Sinput,id_eq,points]
    exact exactPhysical i)
  have Cst : ∀ c ∈ C.changes, c.Structural := by
    intro c hc
    change c ∈ C₁.changes ++ S.changes.map (Change.cast C₁.sameFlag.symm C₁.sameFree.symm) at hc
    rcases List.mem_append.mp hc with left | right
    · change c ∈ C₀.changes ++ B.changes.map (Change.cast C₀.sameFlag.symm C₀.sameFree.symm) at left
      rcases List.mem_append.mp left with left | right
      · exact C₀st c left
      · obtain ⟨c',hc',rfl⟩ := List.mem_map.mp right
        exact Change.Structural.cast _ _ (Bst c' hc')
    · obtain ⟨c',hc',rfl⟩ := List.mem_map.mp right
      rw [Ssteps] at hc'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc'
      rcases hc' with rfl | rfl | rfl <;> exact Change.Structural.cast _ _ trivial
  let H : ProjectedPhysicalCenter X Z clock w := ⟨HA.endpoint,E,C,se,Cp,Ch,Cst,s ∘ v,hs.comp hv,Cidx,oldFields,width⟩
  let Z' := Z.select id strictMono_id
  have sel : Z.SelectedFields Z' id := Endpoint.selectedFields_select Z id strictMono_id
  have fields : Z'.SelectedFields E (s ∘ v) := sel.cancel oldFields
  let pick' : J.Earlier Z' := pick.trans (Z.history.subsequence_earlier id strictMono_id)
  have baseSteps : Z'.instructions = Z.instructions ++ [.select] := Z.history.subsequence_instructions id strictMono_id
  have steps' : Z'.instructions = J.instructions ++ (tail ++ [.select]) := by rw [baseSteps,steps,List.append_assoc]
  have only' : ∀ i ∈ tail ++ [.select], i = .select := by
    intro i hi
    rcases List.mem_append.mp hi with h | h
    · exact only i h
    · simpa using h
  obtain ⟨b,u,dimY,slot,stored⟩ := projection.axis_data_at_section axisH start step pick sect tail steps only
  have adjusted : HA.endpoint.instructions = W.instructions ++ [.select,.select,.adjust] := by
    rw [← S.expands,Ssteps]
    rfl
  have axisReceipt : H.HasAxis i r j l := by
    refine ⟨id,s ∘ v,strictMono_id,hs.comp hv,rfl,fields,Y,W,J,z,start,step,pick',S.earlier,axisH,sect,
      ⟨BA,HA,rfl⟩,heq_of_eq Sinput,⟨tail ++ [.select],steps',only'⟩,b,u,dimY,slot,stored,adjusted⟩
  have adjustedNew : HG.endpoint.instructions = U.instructions ++ [.select,.select,.adjust] := by
    rw [← R.expands,Rsteps]
    rfl
  exact ⟨H,v,HG.endpoint,D,sd,g,axisReceipt,hv,selected,rfl,newFields,starts,ins,pos,height,gnames,
    Eventually.of_forall hitAll,U,K,before,sec,R,rest,
    restSteps,restOnly,⟨BG,HG,rfl⟩,adjustedNew,heq_of_eq Rinput,newIndex,fun i => heq_of_eq (newPoint i)⟩


#print axioms Segment.RetestsStagesPlain.sectionParents
#print axioms Endpoint.physical_reanchor_along
#print axioms Retention.identity_physical_parent_receipt
#print axioms Retention.closed_parent_receipt
#print axioms projected.closed_physical_reference

end InductionCases

end Hilbert16.CleanRoom
