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
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.CompletedPairedCorrection
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TrackingChange
/-! # Exact paired reference points on a common selected clock -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} {p : Retention E D} {sub : ℕ → ℕ}

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Prescribed admitted physical and refined reference points on a
common clock give genuine selected and adjusted endpoints with
unchanged fields and input maps. Their matched start is exact and
all retained embeddings are unchanged. -/
theorem chronological.paired_references (chron : p.chronological sub)
    {g : Retention E.first D.first} {u : ℕ → ℕ} (prim : g.Primitive u) (ins : p.sameInsertion g)
    (t : ℕ → ℕ) (ht : StrictMono t)
    (x : ℕ → Space (E.n+E.k)) (y : ℕ → Space (D.n+D.k))
    (trackE : Tracks E.anchors.point E.b x (sub ∘ t))
    (trackD : Tracks D.anchors.point D.b y t)
    (fixedE : ∀ a i, x a (Fin.natAdd E.n (E.oldFree i)) = E.anchors.point (sub (t a)) (Fin.natAdd E.n (E.oldFree i)))
    (fixedD : ∀ a i, y a (Fin.natAdd D.n (D.oldFree i)) = D.anchors.point (t a) (Fin.natAdd D.n (D.oldFree i)))
    (regimeE : RegimeAt E.field.core x) (regimeD : RegimeAt D.field.core y)
    (project : ∀ᶠ a in atTop, p.project (y a) = x a) :
    ∃ (E' D' : Endpoint source) (q : Retention E' D') (hE : E.Earlier E') (hD : D.Earlier D'),
      q.LiteralStart id ∧ q.chronological id ∧
      (∃ (g' : Retention E'.first D'.first) (v : ℕ → ℕ), g'.Primitive v ∧ q.sameInsertion g') ∧
      E.FieldsAt E' x (sub ∘ t) ∧ D.FieldsAt D' y t ∧
      HEq q.node p.node ∧ HEq q.free p.free ∧ HEq q.ordinary p.ordinary ∧
      HEq (E.inputAt E' hE) (@id (Space (E.n+E.k))) ∧ HEq (D.inputAt D' hD) (@id (Space (D.n+D.k))) ∧
      E.indexAt E' hE = sub ∘ t ∧ D.indexAt D' hD = t ∧
      E'.instructions = E.instructions ++ [.select,.adjust] ∧ D'.instructions = D.instructions ++ [.select,.adjust] := by
  let E₁ := E.history.subsequence (sub ∘ t) (chron.1.1.comp ht)
  let D₁ := D.history.subsequence t ht
  let q := p.selectAnchors (chron.1.1.comp ht) ht
  obtain ⟨_,selected,g₁,primitive,insertion⟩ := chron.paired_selected_start prim ins t ht
  let offE : ℕ → Space (E.n+E.k) := fun a => x a - E.anchors.point (sub (t a))
  let offD : ℕ → Space (D.n+D.k) := fun a => y a - D.anchors.point (t a)
  have smallE : Tendsto offE atTop (𝓝 0) := trackE.tendsto_sub E.anchors.ordinary_converges
  have smallD : Tendsto offD atTop (𝓝 0) := trackD.tendsto_sub D.anchors.ordinary_converges
  have fixedE' (a : ℕ) (i : Fin k) : offE a (Fin.natAdd E.n (E₁.oldFree i)) = 0 := sub_eq_zero.mpr (fixedE a i)
  have fixedD' (a : ℕ) (i : Fin k) : offD a (Fin.natAdd D.n (D₁.oldFree i)) = 0 := sub_eq_zero.mpr (fixedD a i)
  have readE : (fun a => (reindex E.anchors (sub ∘ t) (chron.1.1.comp ht)).point a + offE a) = x := by
    funext a
    change E.anchors.point (sub (t a)) + (x a - E.anchors.point (sub (t a))) = x a
    abel
  have readD : (fun a => (reindex D.anchors t ht).point a + offD a) = y := by
    funext a
    change D.anchors.point (t a) + (y a - D.anchors.point (t a)) = y a
    abel
  let okE : RegimeAt E₁.endpoint.field.core (fun a => (reindex E.anchors (sub ∘ t) (chron.1.1.comp ht)).point a + offE a) := readE.symm ▸ regimeE
  let okD : RegimeAt D₁.endpoint.field.core (fun a => (reindex D.anchors t ht).point a + offD a) := readD.symm ▸ regimeD
  let E₂ := E₁.adjust offE smallE fixedE' okE
  let D₂ := D₁.adjust offD smallD fixedD' okD
  have pointsE : okE.choose.point = x := okE.choose_spec.trans readE
  have pointsD : okD.choose.point = y := okD.choose_spec.trans readD
  have matchedPoints : ∀ᶠ a in atTop, q.project (okD.choose.point a) = okE.choose.point (id a) := by
    rw [pointsE,pointsD]
    exact project
  have next := chronological.paired_adjusted_start (p := q) (sub := id) (old := offE) (new := offD) smallE smallD fixedE' fixedD' okE okD selected primitive insertion matchedPoints
  obtain ⟨start,chron',g₂,proof,ins'⟩ := next
  let e₁ : E.Earlier E₁.endpoint := E.history.subsequence_earlier (sub ∘ t) (chron.1.1.comp ht)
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
  refine ⟨E₂.endpoint,D₂.endpoint,_,e₁.trans e₂,d₁.trans d₂,start,chron',⟨g₂,u,proof,ins'⟩,
    refE,refD,HEq.rfl,HEq.rfl,HEq.rfl,?_,?_,timeE,timeD,?_,?_⟩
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

#print axioms chronological.paired_references

end Hilbert16.CleanRoom.Retention
