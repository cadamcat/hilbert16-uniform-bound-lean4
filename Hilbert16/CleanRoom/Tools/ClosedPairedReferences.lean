import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.ClosedLiftReferences
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.CompletedPairedReferences
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
/-! # Paired reference points on a closed comparison

Two charts compared by a closed comparison are moved to reference points which
the comparison matches: both select synchronized anchors, then adjust them to
the given points. The new comparison is closed on the identity clock, and the
new charts carry the old fields at the reference points.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:138–155,233–262,383–401`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Synchronized reference points on a comparison at a front stage: the moved
comparison is closed on the identity clock with exact hits, and both moved
charts carry the old fields at the reference points. Source: `04-calculus.tex:1107–1137`,
`05-elimination.tex:138–155,233–262,383–401`. -/
theorem FrontStage.paired_references {E D : Endpoint source} {p : Retention E D} {sub : ℕ → ℕ}
    (here : p.FrontStage sub) {l : Bool} (pairs : ClosedPairs p sub true l E.path D.path)
    (names : E.d = D.d)
    (t : ℕ → ℕ) (ht : StrictMono t)
    (x : ℕ → Space (E.n+E.k)) (y : ℕ → Space (D.n+D.k))
    (trackE : Tracks E.anchors.point E.b x (sub ∘ t))
    (trackD : Tracks D.anchors.point D.b y t)
    (fixedE : ∀ a i, x a (Fin.natAdd E.n (E.oldFree i)) = E.anchors.point (sub (t a)) (Fin.natAdd E.n (E.oldFree i)))
    (fixedD : ∀ a i, y a (Fin.natAdd D.n (D.oldFree i)) = D.anchors.point (t a) (Fin.natAdd D.n (D.oldFree i)))
    (regimeE : RegimeAt E.field.core x) (regimeD : RegimeAt D.field.core y)
    (project : ∀ a, p.project (y a) = x a) :
    ∃ (E' D' : Endpoint source) (q : Retention E' D') (hE : E.Earlier E') (hD : D.Earlier D'),
      q.Closed id ∧ q.FrontRoom ∧ q.FrontStage id ∧ ClosedPairs q id true false E'.path D'.path ∧
      E'.d = D'.d ∧
      E.FieldsAt E' x (sub ∘ t) ∧ D.FieldsAt D' y t ∧
      (∀ a, q.project (D'.anchors.point a) = E'.anchors.point a) ∧
      HEq q.node p.node ∧ HEq q.free p.free ∧ HEq q.ordinary p.ordinary ∧ HEq q.slot p.slot ∧
      HEq (E.inputAt E' hE) (@id (Space (E.n+E.k))) ∧ HEq (D.inputAt D' hD) (@id (Space (D.n+D.k))) ∧
      E.indexAt E' hE = sub ∘ t ∧ D.indexAt D' hD = t ∧
      E'.instructions = E.instructions ++ [.select,.adjust] ∧ D'.instructions = D.instructions ++ [.select,.adjust] := by
  have hsub : StrictMono sub := here.1.1
  let E₁ := E.history.subsequence (sub ∘ t) (hsub.comp ht)
  let D₁ := D.history.subsequence t ht
  let offE : ℕ → Space (E.n+E.k) := fun a => x a - E.anchors.point (sub (t a))
  let offD : ℕ → Space (D.n+D.k) := fun a => y a - D.anchors.point (t a)
  have smallE : Tendsto offE atTop (𝓝 0) := trackE.tendsto_sub E.anchors.ordinary_converges
  have smallD : Tendsto offD atTop (𝓝 0) := trackD.tendsto_sub D.anchors.ordinary_converges
  have fixedE' (a : ℕ) (i : Fin k) : offE a (Fin.natAdd E.n (E₁.oldFree i)) = 0 := sub_eq_zero.mpr (fixedE a i)
  have fixedD' (a : ℕ) (i : Fin k) : offD a (Fin.natAdd D.n (D₁.oldFree i)) = 0 := sub_eq_zero.mpr (fixedD a i)
  have readE : (fun a => (reindex E.anchors (sub ∘ t) (hsub.comp ht)).point a + offE a) = x := by
    funext a
    change E.anchors.point (sub (t a)) + (x a - E.anchors.point (sub (t a))) = x a
    abel
  have readD : (fun a => (reindex D.anchors t ht).point a + offD a) = y := by
    funext a
    change D.anchors.point (t a) + (y a - D.anchors.point (t a)) = y a
    abel
  let okE : RegimeAt E₁.endpoint.field.core
      (fun a => (reindex E.anchors (sub ∘ t) (hsub.comp ht)).point a + offE a) := readE.symm ▸ regimeE
  let okD : RegimeAt D₁.endpoint.field.core (fun a => (reindex D.anchors t ht).point a + offD a) :=
    readD.symm ▸ regimeD
  let E₂ := E₁.adjust offE smallE fixedE' okE
  let D₂ := D₁.adjust offD smallD fixedD' okD
  have pointsE : okE.choose.point = x := okE.choose_spec.trans readE
  have pointsD : okD.choose.point = y := okD.choose_spec.trans readD
  have hits : ∀ a, p.project (okD.choose.point a) = okE.choose.point (id a) := by
    intro a
    rw [pointsE, pointsD]
    exact project a
  obtain ⟨closed, room, count, front, pairs'⟩ :=
    select_adjust_closed (old := sub ∘ t) (new := t) (anchor := id) here pairs names (hsub.comp ht) ht
      strictMono_id (fun _ => rfl) smallE smallD fixedE' fixedD' okE okD hits
  let e₁ : E.Earlier E₁.endpoint := E.history.subsequence_earlier (sub ∘ t) (hsub.comp ht)
  let e₂ : E₁.endpoint.Earlier E₂.endpoint := E₁.adjust_earlier offE smallE fixedE' okE
  let d₁ : D.Earlier D₁.endpoint := D.history.subsequence_earlier t ht
  let d₂ : D₁.endpoint.Earlier D₂.endpoint := D₁.adjust_earlier offD smallD fixedD' okD
  have stepE := (Endpoint.at_last_step (D := E₁.endpoint) (E := E₂.endpoint) (i := .adjust) (f := id) (s := id) rfl).choose_spec
  have stepD := (Endpoint.at_last_step (D := D₁.endpoint) (E := D₂.endpoint) (i := .adjust) (f := id) (s := id) rfl).choose_spec
  have preTimeE : E.indexAt E₁.endpoint e₁ = sub ∘ t := E.history.subsequence_indexAt _ _ e₁
  have preTimeD : D.indexAt D₁.endpoint d₁ = t := D.history.subsequence_indexAt _ _ d₁
  have postTimeE : E₁.endpoint.indexAt E₂.endpoint e₂ = id := stepE.2
  have postTimeD : D₁.endpoint.indexAt D₂.endpoint d₂ = id := stepD.2
  have timeE : E.indexAt E₂.endpoint (e₁.trans e₂) = sub ∘ t := by
    rw [Endpoint.indexAt_trans e₁ e₂,preTimeE,postTimeE,Function.comp_id]
  have timeD : D.indexAt D₂.endpoint (d₁.trans d₂) = t := by
    rw [Endpoint.indexAt_trans d₁ d₂,preTimeD,postTimeD,Function.comp_id]
  have clockE : E₂.endpoint.index = E.index ∘ (sub ∘ t) := by
    exact (e₁.trans e₂).index_eq.trans (congrArg (E.index ∘ ·) timeE)
  have clockD : D₂.endpoint.index = D.index ∘ t := by
    exact (d₁.trans d₂).index_eq.trans (congrArg (D.index ∘ ·) timeD)
  have refE : E.FieldsAt E₂.endpoint x (sub ∘ t) := ⟨okE.choose,E₂,rfl,rfl,pointsE,clockE⟩
  have refD : D.FieldsAt D₂.endpoint y t := ⟨okD.choose,D₂,rfl,rfl,pointsD,clockD⟩
  have preMapE : E.inputAt E₁.endpoint e₁ = id := E.history.subsequence_inputAt _ _ e₁
  have preMapD : D.inputAt D₁.endpoint d₁ = id := D.history.subsequence_inputAt _ _ d₁
  have postMapE : E₁.endpoint.inputAt E₂.endpoint e₂ = id := stepE.1
  have postMapD : D₁.endpoint.inputAt D₂.endpoint d₂ = id := stepD.1
  refine ⟨E₂.endpoint,D₂.endpoint,_,e₁.trans e₂,d₁.trans d₂,closed,room,front,pairs',count,
    refE,refD,fun a => hits a,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl,?_,?_,timeE,timeD,?_,?_⟩
  · apply heq_of_eq
    rw [Endpoint.inputAt_trans e₁ e₂,preMapE,postMapE,Function.comp_id]
  · apply heq_of_eq
    rw [Endpoint.inputAt_trans d₁ d₂,preMapD,postMapD,Function.comp_id]
  · have listE : E₁.endpoint.instructions = E.instructions ++ [.select] := E.history.subsequence_instructions _ _
    rw [E₁.adjust_instructions offE smallE fixedE' okE,listE,List.append_assoc]
    rfl
  · have listD : D₁.endpoint.instructions = D.instructions ++ [.select] := D.history.subsequence_instructions _ _
    rw [D₁.adjust_instructions offD smallD fixedD' okD,listD,List.append_assoc]
    rfl

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Reference points on one chart: the chart moved to them carries the old
fields there, and the identity compares the moved chart with itself.
Source: `05-elimination.tex:138–155,383–401`. -/
private theorem identity_references (X : Endpoint source) (t : ℕ → ℕ) (ht : StrictMono t)
    (y : ℕ → Space (X.n+X.k)) (trackD : Tracks X.anchors.point X.b y t)
    (fixedD : ∀ a i, y a (Fin.natAdd X.n (X.oldFree i)) = X.anchors.point (t a) (Fin.natAdd X.n (X.oldFree i)))
    (regimeD : RegimeAt X.field.core y) :
    ∃ (E' D' : Endpoint source) (q : Retention E' D') (hE : X.Earlier E') (hD : X.Earlier D'),
      q.Closed id ∧ E'.d = D'.d ∧
      X.FieldsAt E' y (id ∘ t) ∧ X.FieldsAt D' y t ∧
      (∀ a, q.project (D'.anchors.point a) = E'.anchors.point a) ∧
      HEq q.node (Retention.identity X).node ∧ HEq q.free (Retention.identity X).free ∧
      HEq q.ordinary (Retention.identity X).ordinary ∧ HEq q.slot (Retention.identity X).slot ∧
      HEq (X.inputAt E' hE) (@id (Space (X.n+X.k))) ∧ HEq (X.inputAt D' hD) (@id (Space (X.n+X.k))) ∧
      X.indexAt E' hE = id ∘ t ∧ X.indexAt D' hD = t ∧
      E'.instructions = X.instructions ++ [.select,.adjust] ∧ D'.instructions = X.instructions ++ [.select,.adjust] := by
  let X₁ := X.history.subsequence t ht
  let off : ℕ → Space (X.n+X.k) := fun a => y a - X.anchors.point (t a)
  have small : Tendsto off atTop (𝓝 0) := trackD.tendsto_sub X.anchors.ordinary_converges
  have fixed' (a : ℕ) (i : Fin k) : off a (Fin.natAdd X.n (X₁.oldFree i)) = 0 := sub_eq_zero.mpr (fixedD a i)
  have read : (fun a => (reindex X.anchors t ht).point a + off a) = y := by
    funext a
    change X.anchors.point (t a) + (y a - X.anchors.point (t a)) = y a
    abel
  let ok : RegimeAt X₁.endpoint.field.core (fun a => (reindex X.anchors t ht).point a + off a) :=
    read.symm ▸ regimeD
  let X₂ := X₁.adjust off small fixed' ok
  have points : ok.choose.point = y := ok.choose_spec.trans read
  let e₁ : X.Earlier X₁.endpoint := X.history.subsequence_earlier t ht
  let e₂ : X₁.endpoint.Earlier X₂.endpoint := X₁.adjust_earlier off small fixed' ok
  have step := (Endpoint.at_last_step (D := X₁.endpoint) (E := X₂.endpoint) (i := .adjust) (f := id) (s := id) rfl).choose_spec
  have preTime : X.indexAt X₁.endpoint e₁ = t := X.history.subsequence_indexAt _ _ e₁
  have postTime : X₁.endpoint.indexAt X₂.endpoint e₂ = id := step.2
  have time : X.indexAt X₂.endpoint (e₁.trans e₂) = t := by
    rw [Endpoint.indexAt_trans e₁ e₂,preTime,postTime,Function.comp_id]
  have clock : X₂.endpoint.index = X.index ∘ t :=
    (e₁.trans e₂).index_eq.trans (congrArg (X.index ∘ ·) time)
  have ref : X.FieldsAt X₂.endpoint y t := ⟨ok.choose,X₂,rfl,rfl,points,clock⟩
  have preMap : X.inputAt X₁.endpoint e₁ = id := X.history.subsequence_inputAt _ _ e₁
  have postMap : X₁.endpoint.inputAt X₂.endpoint e₂ = id := step.1
  have map : HEq (X.inputAt X₂.endpoint (e₁.trans e₂)) (@id (Space (X.n+X.k))) := by
    apply heq_of_eq
    rw [Endpoint.inputAt_trans e₁ e₂,preMap,postMap,Function.comp_id]
  have list : X₂.endpoint.instructions = X.instructions ++ [.select,.adjust] := by
    have list₁ : X₁.endpoint.instructions = X.instructions ++ [.select] :=
      X.history.subsequence_instructions _ _
    rw [X₁.adjust_instructions off small fixed' ok,list₁,List.append_assoc]
    rfl
  exact ⟨X₂.endpoint,X₂.endpoint,Retention.identity _,e₁.trans e₂,e₁.trans e₂,.unchanged _,rfl,
    ref,ref,fun a => Retention.identity_project _ _,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl,map,map,time,time,list,list⟩

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Synchronized reference points on a closed comparison of either kind: the
moved comparison is closed on the identity clock with exact hits, and both moved
charts carry the old fields at the reference points. An unchanged comparison
moves its one chart. Source: `04-calculus.tex:1107–1137`,
`05-elimination.tex:138–155,233–262,383–401`. -/
theorem Closed.paired_references {E D : Endpoint source} {p : Retention E D} {sub : ℕ → ℕ}
    (cl : p.Closed sub) (names : E.d = D.d)
    (t : ℕ → ℕ) (ht : StrictMono t)
    (x : ℕ → Space (E.n+E.k)) (y : ℕ → Space (D.n+D.k))
    (trackE : Tracks E.anchors.point E.b x (sub ∘ t))
    (trackD : Tracks D.anchors.point D.b y t)
    (fixedE : ∀ a i, x a (Fin.natAdd E.n (E.oldFree i)) = E.anchors.point (sub (t a)) (Fin.natAdd E.n (E.oldFree i)))
    (fixedD : ∀ a i, y a (Fin.natAdd D.n (D.oldFree i)) = D.anchors.point (t a) (Fin.natAdd D.n (D.oldFree i)))
    (regimeE : RegimeAt E.field.core x) (regimeD : RegimeAt D.field.core y)
    (project : ∀ a, p.project (y a) = x a) :
    ∃ (E' D' : Endpoint source) (q : Retention E' D') (hE : E.Earlier E') (hD : D.Earlier D'),
      q.Closed id ∧ E'.d = D'.d ∧
      E.FieldsAt E' x (sub ∘ t) ∧ D.FieldsAt D' y t ∧
      (∀ a, q.project (D'.anchors.point a) = E'.anchors.point a) ∧
      HEq q.node p.node ∧ HEq q.free p.free ∧ HEq q.ordinary p.ordinary ∧ HEq q.slot p.slot ∧
      HEq (E.inputAt E' hE) (@id (Space (E.n+E.k))) ∧ HEq (D.inputAt D' hD) (@id (Space (D.n+D.k))) ∧
      E.indexAt E' hE = sub ∘ t ∧ D.indexAt D' hD = t ∧
      E'.instructions = E.instructions ++ [.select,.adjust] ∧ D'.instructions = D.instructions ++ [.select,.adjust] := by
  cases cl with
  | stage here pairs =>
    obtain ⟨E',D',q,hE,hD,closed,_,_,_,rest⟩ :=
      here.paired_references pairs names t ht x y trackE trackD fixedE fixedD regimeE regimeD project
    exact ⟨E',D',q,hE,hD,closed,rest⟩
  | unchanged _ =>
    have same : y = x := funext fun a => (Retention.identity_project _ (y a)).symm.trans (project a)
    subst x
    exact identity_references _ t ht y trackD fixedD regimeD

#print axioms FrontStage.paired_references
#print axioms Closed.paired_references

end Hilbert16.CleanRoom.Retention
