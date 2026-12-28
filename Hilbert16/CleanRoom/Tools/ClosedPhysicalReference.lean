import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.ClosedLiftReferences
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedSteps
import Hilbert16.CleanRoom.Tools.CoarseLeadingSelection
import Hilbert16.CleanRoom.Tools.ComposedStartClosed
import Hilbert16.CleanRoom.Tools.PromotionCompletedPhysicalParentOnClock
import Hilbert16.CleanRoom.Tools.PromotionPairedPhysicalReference
import Hilbert16.CleanRoom.Tools.PromotionPhysicalPoints
import Hilbert16.CleanRoom.Tools.PromotionSelectedPhysicalSection
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
/-! # Physical reference anchors on a closed stage comparison

The two charts of a closed stage comparison select synchronized
subsequences of their anchors and move them to the prescribed ordinary
points; the comparison of the moved charts is closed on the identity clock.
On the parent before a center section this gives the physical parents of the
old and the new section on one clock, with their zero sections at the
selected anchors. Source: `04-calculus.tex:1107–1137`,
`05-elimination.tex:138–155,233–262,383–401,636–649,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology
open private Hilbert16.CleanRoom.Endpoint.selectAnchors_path from Hilbert16.CleanRoom.Calculus.RetestPairedSelection

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- Synchronized selections keep a closed stage comparison closed in the
stage form. Source: `04-calculus.tex:1107–1137`. -/
theorem select_closed {E D : Endpoint source} {p : Retention E D} {sub : ℕ → ℕ}
    (here : p.FrontStage sub) {l : Bool} (pairs : ClosedPairs p sub true l E.path D.path)
    (names : E.d = D.d) {old new anchor : ℕ → ℕ} (hold : StrictMono old) (hnew : StrictMono new)
    (hanchor : StrictMono anchor) (clock : ∀ a, sub (new a) = old (anchor a)) :
    (p.selectAnchors hold hnew).FrontStage anchor ∧
      ClosedPairs (p.selectAnchors hold hnew) anchor true false (E.selectAnchors old hold).path
        (D.selectAnchors new hnew).path ∧
      (E.selectAnchors old hold).d = (D.selectAnchors new hnew).d := by
  have pairsT : ClosedPairs p sub true true E.path D.path := by
    cases l with
    | false => exact pairs.allow_last
    | true => exact pairs
  have closed : p.Closed sub := .stage here pairsT
  let E₁ := E.selectAnchors old hold
  let D₁ := D.selectAnchors new hnew
  let out₁ := p.selectAnchors hold hnew
  have same₁ : out₁.SameStage anchor :=
    p.sameStage_selectAnchors hold hnew here.1 hanchor (Eventually.of_forall clock)
  have ins₁ : out₁.sameInsertion p := ⟨HEq.rfl, HEq.rfl, here.2.1, rfl⟩
  have room₁ : out₁.FrontRoom := here.2.2.2.1.selectAnchors hold hnew
  obtain ⟨prior, oldMap, oldTime⟩ := Endpoint.at_last_step (E.selectAnchors_path old hold)
  obtain ⟨later, newMap, newTime⟩ := Endpoint.at_last_step (D.selectAnchors_path new hnew)
  have left₁ : E₁.path = Position.append E E.path .select (E.inputAt E₁ prior) (E.indexAt E₁ prior) := by
    rw [oldMap, oldTime]
    exact E.selectAnchors_path old hold
  have right₁ : D₁.path = Position.append D D.path .select (D.inputAt D₁ later) (D.indexAt D₁ later) := by
    rw [newMap, newTime]
    exact D.selectAnchors_path new hnew
  have pairs₁ := pairs.append_nonstore closed here.2.2.2.1 (fun _ => names) here.1 (out := out₁) ins₁ rfl
    (fun _ => rfl) prior later left₁ right₁ (by simp [Retention.step]) rfl
    (by rw [oldTime, newTime]; exact clock)
    (by
      intro a' b'
      have oldInput : E.inputAt E₁ a' = id := oldMap
      have newInput : D.inputAt D₁ b' = id := newMap
      rw [oldInput, newInput]
      exact fun _ => Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => rfl)
    (fun _ => trivial) (.of_not_narrow fun _ _ h => by cases h)
  have front₁ : out₁.FrontStage anchor :=
    here.advance prior later ins₁ same₁ here.2.1 here.2.2.1 room₁
  have closed₁ : out₁.Closed anchor := .stage front₁ pairs₁.1.allow_last
  exact ⟨front₁, pairs₁.1, pairs₁.2 rfl⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4800000 in
/-- One common physical clock for two tracked points of a closed stage
comparison: both charts select and then correct at fixed free coordinates,
and the comparison of the corrected charts is closed on the identity clock. -/
theorem closed_paired_physical_reference {E D : Endpoint source} (p : Retention E D)
    {t u v : ℕ → ℕ} (here : p.FrontStage t) {l : Bool}
    (pairs : ClosedPairs p t true l E.path D.path) (names : E.d = D.d)
    (oldMono : StrictMono u) (newMono : StrictMono v) (clock : ∀ i, t (v i) = u i)
    {x : ℕ → Space (D.n+D.k)} {y : ℕ → Space (E.n+E.k)}
    (newTrack : Tracks D.anchors.point D.b x v) (oldTrack : Tracks E.anchors.point E.b y u)
    (newInside : ∀ᶠ i in atTop, x i ∈ D.field.core.realDomain)
    (oldInside : ∀ᶠ i in atTop, y i ∈ E.field.core.realDomain)
    (project : ∀ᶠ i in atTop, p.project (x i) = y i)
    (newFree : ∀ᶠ i in atTop, D.field.freeInput (x i) = D.field.freeInput (D.anchors.point (v i)))
    (oldFree : ∀ᶠ i in atTop, E.field.freeInput (y i) = E.field.freeInput (E.anchors.point (u i))) :
    ∃ (s : ℕ → ℕ) (B : PacketRegimeWitness E.field.core) (C : PacketRegimeWitness D.field.core)
      (H : StageHistory source E.slots B) (G : StageHistory source D.slots C)
      (S : Segment E E H.endpoint) (R : Segment D D G.endpoint) (q : Retention H.endpoint G.endpoint),
      StrictMono s ∧ B.point = y ∘ s ∧ C.point = x ∘ s ∧
      S.Plain ∧ R.Plain ∧ S.changes = [.select,.select,.adjust] ∧ R.changes = [.select,.select,.adjust] ∧
      E.inputAt H.endpoint S.earlier = id ∧ D.inputAt G.endpoint R.earlier = id ∧
      E.indexAt H.endpoint S.earlier = u ∘ s ∧ D.indexAt G.endpoint R.earlier = v ∘ s ∧
      q.Closed id ∧ p.sameInsertion q ∧ ∀ i, q.project (C.point i) = B.point i := by
  obtain ⟨here₁,pairs₁,names₁⟩ := select_closed here pairs names oldMono newMono strictMono_id
    (fun a => clock a)
  let E₁ := E.selectAnchors u oldMono
  let D₁ := D.selectAnchors v newMono
  let p₁ := p.selectAnchors oldMono newMono
  have nt : Tracks D₁.anchors.point D.b x id := ⟨tendsto_id,newTrack.2.1,newTrack.2.2⟩
  have ot : Tracks E₁.anchors.point E.b y id := ⟨tendsto_id,oldTrack.2.1,oldTrack.2.2⟩
  obtain ⟨a,ha,regX,keep⟩ := nt.select_regime newInside (project.and (newFree.and oldFree))
  let U := E₁.selectAnchors a ha
  have ot₂ : Tracks U.anchors.point E.b (y ∘ a) id := by
    refine ⟨tendsto_id,ot.2.1.comp ha.tendsto_atTop,?_⟩
    intro ε hε
    exact ha.tendsto_atTop.eventually (ot.2.2 ε hε)
  obtain ⟨c,hc,regY,_⟩ := ot₂.select_regime (ha.tendsto_atTop.eventually oldInside) (Eventually.of_forall fun _ => True.intro)
  let s := a ∘ c
  have hs : StrictMono s := ha.comp hc
  have regX' : RegimeAt D.field.core (x ∘ s) := by
    obtain ⟨BB,points⟩ := regX
    exact ⟨reindex BB c hc,funext fun i => congrFun points (c i)⟩
  let E₂ := E₁.selectAnchors s hs
  let D₂ := D₁.selectAnchors s hs
  let p₂ := p₁.selectAnchors hs hs
  let old (i : ℕ) : Space (E₂.n+E₂.k) := y (s i) - E.anchors.point (u (s i))
  let new (i : ℕ) : Space (D₂.n+D₂.k) := x (s i) - D.anchors.point (v (s i))
  have oldSmall : Tendsto old atTop (𝓝 0) := (oldTrack.tendsto_sub E.anchors.ordinary_converges).comp hs.tendsto_atTop
  have newSmall : Tendsto new atTop (𝓝 0) := (newTrack.tendsto_sub D.anchors.ordinary_converges).comp hs.tendsto_atTop
  have oldFixed : ∀ i j, old i (Fin.natAdd E₂.n (E₂.oldFree j)) = 0 := by
    intro i j
    exact sub_eq_zero.mpr (congrFun (keep (c i)).2.2 (E.oldFree j))
  have newFixed : ∀ i j, new i (Fin.natAdd D₂.n (D₂.oldFree j)) = 0 := by
    intro i j
    exact sub_eq_zero.mpr (congrFun (keep (c i)).2.1 (D.oldFree j))
  have oldEq : (fun i => E₂.anchors.point i + old i) = y ∘ s := by
    funext i
    change E.anchors.point (u (s i)) + (y (s i) - E.anchors.point (u (s i))) = y (s i)
    abel
  have newEq : (fun i => D₂.anchors.point i + new i) = x ∘ s := by
    funext i
    change D.anchors.point (v (s i)) + (x (s i) - D.anchors.point (v (s i))) = x (s i)
    abel
  have oldRoom : RegimeAt E₂.field.core (fun i => E₂.anchors.point i + old i) := oldEq.symm ▸ regY
  have newRoom : RegimeAt D₂.field.core (fun i => D₂.anchors.point i + new i) := newEq.symm ▸ regX'
  let H := E₂.history.adjust old oldSmall oldFixed oldRoom
  let G := D₂.history.adjust new newSmall newFixed newRoom
  let q := p₂.adjustCoordinates oldSmall newSmall oldFixed newFixed oldRoom newRoom
  have hits : ∀ i, p₁.project (newRoom.choose.point i) = oldRoom.choose.point (id i) := by
    intro i
    rw [newRoom.choose_spec,oldRoom.choose_spec,newEq,oldEq]
    exact (keep (c i)).1
  obtain ⟨closedQ,_,_,_,_⟩ := select_adjust_closed here₁ pairs₁ names₁ hs hs strictMono_id
    (fun _ => rfl) oldSmall newSmall oldFixed newFixed oldRoom newRoom hits
  let e₁ : Segment E E E₁ := Segment.selectPrefix E u oldMono
  let d₁ : Segment D D D₁ := Segment.selectPrefix D v newMono
  let e₂ : Segment E₁ E₁ E₂ := Segment.selectPrefix E₁ s hs
  let d₂ : Segment D₁ D₁ D₂ := Segment.selectPrefix D₁ s hs
  let eh := E₂.history.adjust_earlier old oldSmall oldFixed oldRoom
  let dh := D₂.history.adjust_earlier new newSmall newFixed newRoom
  let e₃ : Segment E₂ E₂ H.endpoint := Segment.single eh rfl rfl .adjust (E₂.history.adjust_instructions old oldSmall oldFixed oldRoom).symm
  let d₃ : Segment D₂ D₂ G.endpoint := Segment.single dh rfl rfl .adjust (D₂.history.adjust_instructions new newSmall newFixed newRoom).symm
  let S := (e₁.extend e₂).extend e₃
  let R := (d₁.extend d₂).extend d₃
  have same : p.sameInsertion q := ⟨HEq.rfl,HEq.rfl,closedQ.passive,rfl⟩
  have ELast := (Endpoint.at_last_step (D := E₂) (E := H.endpoint) (i := .adjust) (f := id) (s := id) rfl).choose_spec
  have DLast := (Endpoint.at_last_step (D := D₂) (E := G.endpoint) (i := .adjust) (f := id) (s := id) rfl).choose_spec
  have ein : E.inputAt E₁ e₁.earlier = id := E.history.subsequence_inputAt u oldMono e₁.earlier
  have din : D.inputAt D₁ d₁.earlier = id := D.history.subsequence_inputAt v newMono d₁.earlier
  have ein₂ : E₁.inputAt E₂ e₂.earlier = id := E₁.history.subsequence_inputAt s hs e₂.earlier
  have din₂ : D₁.inputAt D₂ d₂.earlier = id := D₁.history.subsequence_inputAt s hs d₂.earlier
  have eidx : E.indexAt E₁ e₁.earlier = u := E.history.subsequence_indexAt u oldMono e₁.earlier
  have didx : D.indexAt D₁ d₁.earlier = v := D.history.subsequence_indexAt v newMono d₁.earlier
  have eidx₂ : E₁.indexAt E₂ e₂.earlier = s := E₁.history.subsequence_indexAt s hs e₂.earlier
  have didx₂ : D₁.indexAt D₂ d₂.earlier = s := D₁.history.subsequence_indexAt s hs d₂.earlier
  refine ⟨s,oldRoom.choose,newRoom.choose,H,G,S,R,q,hs,oldRoom.choose_spec.trans oldEq,newRoom.choose_spec.trans newEq,
    ⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl,?_,?_,?_,?_,closedQ,same,fun i => hits i⟩
  · change E.inputAt H.endpoint ((e₁.earlier.trans e₂.earlier).trans eh) = id
    rw [Endpoint.inputAt_trans (e₁.earlier.trans e₂.earlier) eh,Endpoint.inputAt_trans e₁.earlier e₂.earlier,ein,ein₂,ELast.1]
    rfl
  · change D.inputAt G.endpoint ((d₁.earlier.trans d₂.earlier).trans dh) = id
    rw [Endpoint.inputAt_trans (d₁.earlier.trans d₂.earlier) dh,Endpoint.inputAt_trans d₁.earlier d₂.earlier,din,din₂,DLast.1]
    rfl
  · change E.indexAt H.endpoint ((e₁.earlier.trans e₂.earlier).trans eh) = u ∘ s
    rw [Endpoint.indexAt_trans (e₁.earlier.trans e₂.earlier) eh,Endpoint.indexAt_trans e₁.earlier e₂.earlier,eidx,eidx₂,ELast.2]
    rfl
  · change D.indexAt G.endpoint ((d₁.earlier.trans d₂.earlier).trans dh) = v ∘ s
    rw [Endpoint.indexAt_trans (d₁.earlier.trans d₂.earlier) dh,Endpoint.indexAt_trans d₁.earlier d₂.earlier,didx,didx₂,DLast.2]
    rfl


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- The parent before the section of a center and the parent before the
paired section of a closed stage comparison are reanchored on one clock at the
prescribed physical value of the transverse coordinate; their zero sections
retain the selected anchors of the center and of the start, and the moved
parents are compared by a closed comparison on the identity clock. -/
theorem closed_physical_parent_receipt {W J Z I : Endpoint source} (p : Retention Z I)
    {s : ℕ → ℕ} (hs : StrictMono s)
    (sect : SectionOf W J) (pick : J.Earlier Z) (tail : List Instruction)
    (steps : Z.instructions = J.instructions ++ tail) (only : ∀ i ∈ tail, i = .select)
    {U K : Endpoint source} (before : K.Earlier I) (g : Retention W U) {t : ℕ → ℕ}
    (sec : SectionOf U K) (ghere : g.FrontStage t) {l : Bool}
    (gpairs : ClosedPairs g t true l W.path U.path) (gnames : W.d = U.d) (ins : p.sameInsertion g)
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
  obtain ⟨N,good⟩ := eventually_atTop.mp (href.tendsto_atTop.eventually clock)
  let r := reference ∘ (· + N)
  have hN : StrictMono (· + N : ℕ → ℕ) := fun _ _ h => Nat.add_lt_add_right h N
  have hr : StrictMono r := href.comp hN
  let u := W.indexAt Z (sect.2.2.2.1.trans pick) ∘ s ∘ r
  let v := U.indexAt I (sec.2.2.2.1.trans before) ∘ r
  have hu : StrictMono u := (Endpoint.indexAt_strictMono (sect.2.2.2.1.trans pick)).comp (hs.comp hr)
  have hv : StrictMono v := (Endpoint.indexAt_strictMono (sec.2.2.2.1.trans before)).comp hr
  let j := Fin.cast sect.1.symm (Fin.last J.n)
  let z := w ∘ s ∘ r
  have clockAll : ∀ i, t (v i) = u i := fun i => good (i+N) (Nat.le_add_left _ _)
  have clock' : ∀ᶠ i in atTop, t (v i) = u i := Eventually.of_forall clockAll
  have small' : Tendsto z atTop (𝓝 (W.b j)) := by
    rw [sect.zero_parent_base,Pi.zero_apply]
    exact small.comp (hs.comp hr).tendsto_atTop
  obtain ⟨newTrack,oldTrack,newInside,oldInside,pr,newFree,oldFree⟩ :=
    g.matched_ordinary_physical_points ghere.1 hu hv clock' j small'
  obtain ⟨a,BA,CA,H,G,S,R,q,ha,oldPoints,newPoints,Sp,Rp,Ssteps,Rsteps,Sinput,Rinput,Sidx,Ridx,starts,ret,hitQ⟩ :=
    g.closed_paired_physical_reference ghere gpairs gnames hu hv clockAll newTrack oldTrack newInside oldInside pr
      (Eventually.of_forall newFree) (Eventually.of_forall oldFree)
  let a' := r ∘ a
  have ha' : StrictMono a' := hr.comp ha
  have oldTime : W.indexAt H.endpoint S.earlier = W.indexAt Z (sect.2.2.2.1.trans pick) ∘ (s ∘ a') := Sidx
  have oldPoint (i : ℕ) : BA.point i = Function.update (W.anchors.point (W.indexAt Z (sect.2.2.2.1.trans pick) ((s ∘ a') i))) sect.transverseIndex (w ((s ∘ a') i)) := congrFun oldPoints i
  obtain ⟨E,se,efields,height⟩ := sect.selected_physical_section pick tail steps only BA H S (s ∘ a') (hs.comp ha') w oldTime oldPoint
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
    have read := ghere.2.1.1 j
    change (g.ordinary j).val = U.n-W.n+J.n at read
    change U.n-W.n+E.n = K.n
    rw [edim,← read,pos]
  refine ⟨a',BA,H,CA,G,S,R,E,D,se,sd,q,ha',⟨(· + N) ∘ a,hN.comp ha,rfl⟩,efields,dfields,Sp,Rp,Ssteps,Rsteps,Sinput,Rinput,oldTime,starts,ret',newPos,height,height',?_,newTime,?_,hitQ⟩
  · intro i
    exact (oldPoint i).trans (sect.physical_reference_update pick tail steps only w ((s ∘ a') i))
  · intro i
    exact (newPoint' i).trans (sec.physical_reference_update before rest restSteps restOnly (w ∘ s) (a' i))


#print axioms select_closed
#print axioms closed_paired_physical_reference
#print axioms closed_physical_parent_receipt

end Hilbert16.CleanRoom.Retention
