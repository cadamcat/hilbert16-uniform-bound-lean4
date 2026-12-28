import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestFreeCorrectionCase
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.CoarseLeadingSelection
import Hilbert16.CleanRoom.Tools.PhysicalReanchor
import Hilbert16.CleanRoom.Tools.RestrictionAncestorFields
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
/-! # Paired physical reference anchors

The common clock of an earlier retest allows the two charts to be
reanchored at prescribed ordinary points simultaneously, preserving
its actual preceding comparison. Source: `04-calculus.tex:1121–1135`,
`05-elimination.tex:383–401,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)

/-- Updating a retained independent coordinate commutes with the
exact coordinate projection. -/
theorem project_update_PromotionPairedPhysicalReference (x : Space (D.n+D.k)) (j : Fin (E.n+E.k)) (v : ℝ) :
    p.project (Function.update x (p.position j) v) = Function.update (p.project x) j v := by
  rw [p.project_eq]
  funext i
  simp [Function.update_apply,p.position_injective.eq_iff]

private theorem project_sub (x y : Space (D.n+D.k)) : p.project (x-y) = p.project x-p.project y := by
  rw [p.project_eq]
  funext i
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4800000 in
/-- Choose one common physical clock for the two tracked ordinary
points. The two actual continuations select and correct at fixed
free coordinates, retaining the exact primitive and chronological
comparison of the preceding retest. -/
theorem paired_physical_reference {t u v : ℕ → ℕ} (chron : p.chronological t)
    (primitive : ∃ (g : Retention E.first D.first) (s : ℕ → ℕ), g.Primitive s ∧ p.sameInsertion g)
    (oldMono : StrictMono u) (newMono : StrictMono v)
    (clock : ∀ᶠ i in atTop, t (v i) = u i)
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
      q.LiteralStart id ∧ p.sameInsertion q := by
  let E₁ := E.selectAnchors u oldMono
  let D₁ := D.selectAnchors v newMono
  let p₁ := p.selectAnchors oldMono newMono
  have ch₁ : p₁.chronological id := p.chronological_selectAnchors oldMono newMono chron strictMono_id clock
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
  have ch₂ : p₂.chronological id := p₁.chronological_selectAnchors hs hs ch₁ strictMono_id (Eventually.of_forall fun _ => rfl)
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
  have shift : ∀ᶠ i in atTop, p₂.project (new i) = old i := by
    filter_upwards [ch₂.1.2.1] with i hi
    change p.project (D.anchors.point (v (s i))) = E.anchors.point (u (s i)) at hi
    change p.project (x (s i) - D.anchors.point (v (s i))) = y (s i) - E.anchors.point (u (s i))
    have eq : p.project (x (s i)) = y (s i) := (keep (c i)).1
    rw [p.project_sub,eq,hi]
  have room : p₂.CorrectionRoom newRoom.choose.point := by
    apply p₂.correctionRoom_of_fixedFree ch₂.1
    intro i
    rw [newRoom.choose_spec,newEq]
    exact (keep (c i)).2.1
  have ch : q.chronological id := p₂.chronological_adjustCoordinates oldSmall newSmall oldFixed newFixed oldRoom newRoom ch₂ shift room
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
  have same : p.sameInsertion q := ⟨HEq.rfl,HEq.rfl,ch.2.1,rfl⟩
  have start : q.LiteralStart id := by
    refine Or.inr ⟨ch,ch.1.formulas,ch.1.leading,?_⟩
    change ∃ (g : Retention H.endpoint.first G.endpoint.first) (u : ℕ → ℕ), g.Primitive u ∧ q.sameInsertion g
    rw [← S.earlier.first_eq_RestrictionAncestorFields,← R.earlier.first_eq_RestrictionAncestorFields]
    obtain ⟨g,i,pg,sg⟩ := primitive
    exact ⟨g,i,pg,sg.1.trans same.1.symm,sg.2.1.trans same.2.1.symm,sg.2.2.1,sg.2.2.2.trans same.2.2.2.symm⟩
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
    ⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl,?_,?_,?_,?_,start,same⟩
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

#print axioms project_update_PromotionPairedPhysicalReference
#print axioms paired_physical_reference

end Hilbert16.CleanRoom.Retention
