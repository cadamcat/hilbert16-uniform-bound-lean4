import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.IncludedComposition
import Hilbert16.CleanRoom.Tools.PromotionSectionRowLibrary
import Hilbert16.CleanRoom.Tools.RestrictionMatchesAlong
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.VisibleChart
/-! # The visible start at every earlier chart

A start of a visible recipe compares the new chart with the old one at the
same stage, pairs the old operations with the new ones in their order, with
quiet operations between, and carries a chart of its own front run on which
the first charts are compared and whose room projects into the old first room.
It does so for the old chart and, with a start of the same kind, for every
earlier chart of it, at a matched earlier chart of the new calculation.
Source: `03-separation.tex:91–93`, `04-calculus.tex:1107–1137`,
`05-elimination.tex:233–239,254–262`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The start at one stage: the comparison at the stage, the pairing of the
old operations with the new ones, and a front chart which carries the
comparison of the first charts and the inclusion of its room. -/
def StageStart {X D : Endpoint source} (p : Retention X D) (s : ℕ → ℕ) : Prop :=
  p.SameStage s ∧ p.Passive ∧ p.EmbeddedFreeSteps s ∧
    ∃ (Q : Endpoint source) (g : Retention X.first Q), Q.FrontOf D ∧ g.FrontMatch ∧
      p.sameInsertion g ∧ MapsTo g.project Q.field.core.realDomain X.first.field.core.realDomain

/-- The old names of an earlier stage keep the slots which the start gives them. -/
def SlotsAlong {X D X' I : Endpoint source} (p : Retention X D) (q : Retention X' I) : Prop :=
  ∀ i : Fin (X'.d+1), ∃ j : Fin (X.d+1), j.val = i.val ∧ (p.slot j).val = (q.slot i).val

/-- The new chart keeps the old free domain: a point whose free inputs are
admitted by the old chart has its free inputs in the new free domain. -/
def KeepsFree {X D : Endpoint source} (p : Retention X D) : Prop :=
  ∀ z : Space (D.n+D.k), p.FreeAdmitted z → D.field.freeInput z ∈ D.field.core.freeDomain

/-- A start for the old chart and, with a start of the same kind, for every
strictly earlier chart of it: at a matched earlier chart of the new
calculation, with the same insertion, the same slots for the old names, the
clock read there, and the maps of the earlier chart along every admitted
regime of the new chart. -/
inductive ClosedStart : {X D : Endpoint source} → Retention X D → (ℕ → ℕ) → Prop
  | unchanged (X : Endpoint source) : ClosedStart (Retention.identity X) id
  | stage {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} (here : p.StageStart s)
      (chart : ∀ x ∈ X.path, Endpoint source)
      (before : ∀ x (hx : x ∈ X.path), (chart x hx).Earlier D)
      (q : ∀ x (hx : x ∈ X.path), Retention x.before (chart x hx))
      (t : ∀ x ∈ X.path, ℕ → ℕ)
      (closed : ∀ x (hx : x ∈ X.path), ClosedStart (q x hx) (t x hx))
      (insertion : ∀ x (hx : x ∈ X.path), p.sameInsertion (q x hx))
      (slots : ∀ x (hx : x ∈ X.path), p.SlotsAlong (q x hx))
      (clock : ∀ x (hx : x ∈ X.path), ∀ᶠ a in atTop,
        t x hx ((chart x hx).indexAt D (before x hx) a) =
          x.before.indexAt X (Endpoint.before_earlier hx) (s a))
      (maps : ∀ x (hx : x ∈ X.path), p.AlongFree fun z =>
        (q x hx).project ((chart x hx).inputAt D (before x hx) z) =
          x.before.inputAt X (Endpoint.before_earlier hx) (p.project z)) :
      ClosedStart p s

/-- The unchanged comparison adds no ordinary input. -/
theorem identity_passive (X : Endpoint source) : (Retention.identity X).Passive :=
  ⟨fun i => by simp [Retention.identity], fun j hj => (hj ⟨j, rfl⟩).elim⟩

/-- The unchanged start. -/
theorem identity_closedStart (X : Endpoint source) : (Retention.identity X).ClosedStart id :=
  .unchanged X

/-- A closed start adds its ordinary inputs in one passive block. -/
theorem ClosedStart.passive {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    (h : p.ClosedStart s) : p.Passive := by
  cases h with
  | unchanged X => exact identity_passive X
  | stage here => exact here.2.1

private theorem refl_heq {a a' : ℕ} (h : a = a') :
    HEq (OrderIso.refl (Fin a)).toOrderEmbedding (OrderIso.refl (Fin a')).toOrderEmbedding := by
  subst h
  rfl

/-- The unchanged comparison of a chart and that of an earlier chart have
the same insertion. -/
theorem identity_sameInsertion_earlier {X X' : Endpoint source} (h : X'.Earlier X) :
    (Retention.identity X).sameInsertion (Retention.identity X') := by
  have hm : X'.m = X.m := congrArg Sigma.fst h.frame_eq
  have hk : X'.k = X.k := congrArg (fun x : Σ a b : ℕ, FlagSignature a b => x.2.1) h.frame_eq
  exact ⟨refl_heq hm, refl_heq hk, identity_passive X', by omega⟩

/-- A closed start of a chart contains a start of the same kind for each
earlier chart, the chart itself included. -/
theorem ClosedStart.ancestor {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    (start : p.ClosedStart s) {X' : Endpoint source} (h : X'.Earlier X) :
    ∃ (I : Endpoint source) (before : I.Earlier D) (q : Retention X' I) (t : ℕ → ℕ),
      q.ClosedStart t ∧ p.sameInsertion q ∧ p.SlotsAlong q ∧
      (∀ᶠ a in atTop, t (I.indexAt D before a) = X'.indexAt X h (s a)) ∧
      p.AlongFree fun z => q.project (I.inputAt D before z) = X'.inputAt X h (p.project z) := by
  rcases h with rfl | ⟨x, hx, rfl⟩
  · have hD : D.Earlier D := Or.inl rfl
    have hX : X'.Earlier X' := Or.inl rfl
    refine ⟨D, hD, p, s, start, ⟨HEq.rfl, HEq.rfl, start.passive, rfl⟩,
      fun i => ⟨i, rfl, rfl⟩, ?_, ?_⟩
    · change ∀ᶠ a in atTop, s (D.indexAt D hD a) = X'.indexAt X' hX (s a)
      rw [Endpoint.indexAt_refl hD, Endpoint.indexAt_refl hX]
      exact Eventually.of_forall fun _ => rfl
    · change p.AlongFree fun z => p.project (D.inputAt D hD z) = X'.inputAt X' hX (p.project z)
      rw [Endpoint.inputAt_refl hD, Endpoint.inputAt_refl hX]
      intro W
      exact Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => rfl
  · cases start with
    | unchanged X =>
      refine ⟨x.before, Endpoint.before_earlier hx, Retention.identity x.before, id, .unchanged _,
        identity_sameInsertion_earlier (Endpoint.before_earlier hx), fun i => ?_,
        Eventually.of_forall fun _ => rfl, ?_⟩
      · have le := (Endpoint.before_earlier hx).d_le
        exact ⟨⟨i.val, by omega⟩, rfl, rfl⟩
      · intro W
        refine Eventually.of_forall fun _ _ => Eventually.of_forall fun z => ?_
        rw [Retention.identity_project, Retention.identity_project]
    | stage here chart before q t closed insertion slots clock maps =>
      exact ⟨chart x hx, before x hx, q x hx, t x hx, closed x hx, insertion x hx, slots x hx,
        clock x hx, maps x hx⟩

/-- A start at one stage compares the first charts after a front run. -/
theorem StageStart.firstCompared {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    (h : p.StageStart s) : p.FirstCompared := by
  obtain ⟨_,_,_,Q,g,front,compared,insertion,_⟩ := h
  exact ⟨Q,g,front,compared,insertion⟩

/-- A start at one stage is a start of a segment. -/
theorem StageStart.starts {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    (h : p.StageStart s) : p.Starts s :=
  .inr ⟨⟨h.1,h.2.1,.inr (h.2.2.1.at_anchors h.1)⟩,h.1.formulas,h.1.leading,h.firstCompared⟩

/-- A closed start is a start of a segment. -/
theorem ClosedStart.starts {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    (h : p.ClosedStart s) : p.Starts s := by
  cases h with
  | unchanged X => exact .inl ⟨rfl, HEq.rfl, rfl⟩
  | stage here => exact here.starts

/-- Slots agree through two successive starts. -/
theorem SlotsAlong.compose {X I J X' I' J' : Endpoint source} {p : Retention X I} {q : Retention I J}
    {p' : Retention X' I'} {q' : Retention I' J'} (first : p.SlotsAlong p') (second : q.SlotsAlong q') :
    (p.compose q).SlotsAlong (p'.compose q') := by
  intro i
  obtain ⟨j, hj, hv⟩ := first i
  obtain ⟨l, hl, hw⟩ := second (p'.slot i)
  have eq : l = p.slot j := Fin.ext (hl.trans hv.symm)
  subst eq
  exact ⟨j, hj, hw⟩

/-- The distinguished name of the composed calculation is the name which the
response reads at the distinguished name of the prefix, when the response keeps
the slots of the old names at the matched chart. -/
theorem SlotsAlong.composed_outputSlot_val {X I E J I' E' : Endpoint source}
    (C : Segment X I E) (V : Segment X J I') (S : Segment E I' E') (q : Retention I J)
    (ret : V.retention = C.retention.compose q) (slots : S.retention.SlotsAlong q)
    (i : Fin (X.d+1)) (h₁ : X.d ≤ E'.d) (h₂ : X.d ≤ E.d) (h₃ : E.d ≤ E'.d) :
    ((V.extend S.suffix).outputSlot i h₁).val = (S.outputSlot (C.outputSlot i h₂) h₃).val := by
  unfold Segment.outputSlot
  simp only [Fin.val_castLE]
  have read : (V.extend S.suffix).retention = C.retention.compose q := ret
  rw [read]
  show (q.slot (C.retention.slot i)).val =
    (S.retention.slot (Fin.castLE (Nat.succ_le_succ C.earlier.d_le) (C.retention.slot i))).val
  obtain ⟨j, hj, hv⟩ := slots (C.retention.slot i)
  have eq : j = Fin.castLE (Nat.succ_le_succ C.earlier.d_le) (C.retention.slot i) :=
    Fin.ext (by simpa using hj)
  rw [← eq, hv]

private theorem project_continuous_stage {E D : Endpoint source} (p : Retention E D) :
    Continuous (p.project (𝕜 := ℝ)) := by
  apply continuous_pi
  intro q
  induction q using Fin.addCases with
  | left i =>
    simp only [project,Fin.append_left]
    exact continuous_apply _
  | right j =>
    simp only [project,Fin.append_right]
    exact continuous_apply _

/-- A relation along admitted regimes holds on any sequence whose every
subsequence contains an actual regime. -/
theorem AlongFree.on_sequence {E D : Endpoint source} {g : Retention E D}
    {test : Space (D.n+D.k) → Prop} (h : g.AlongFree test) (x : ℕ → Space (D.n+D.k))
    (lift : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ s : ℕ → ℕ, StrictMono s ∧
      RegimeAt D.field.core (x ∘ φ ∘ s)) :
    ∀ᶠ a in atTop, g.FreeAdmitted (x a) → ∀ᶠ y in 𝓝 (x a), test y := by
  apply eventually_of_subseq
  intro φ hφ
  obtain ⟨s,_,W,eq⟩ := lift φ hφ
  refine ⟨s,?_⟩
  have cmp := h W
  rw [eq] at cmp
  exact cmp

/-- A weaker relation holds along the same regimes. -/
theorem AlongFree.mono {E D : Endpoint source} {g : Retention E D}
    {test test' : Space (D.n+D.k) → Prop} (h : g.AlongFree test) (imp : ∀ z, test z → test' z) :
    g.AlongFree test' := by
  intro W
  filter_upwards [h W] with a near adm
  exact (near adm).mono imp

/-- Along every regime of the last chart, a point admitted by the old free
domain of the composite is eventually admitted by the free domain of the
middle chart. -/
def AdmitsThrough {E D K : Endpoint source} (g : Retention E D) (h : Retention D K) : Prop :=
  ∀ W : PacketRegimeWitness K.field.core, ∀ᶠ a in atTop,
    (g.compose h).FreeAdmitted (W.point a) → h.FreeAdmitted (W.point a)

private theorem compose_admitted {E D K : Endpoint source} {g : Retention E D} {h : Retention D K}
    {z : Space (K.n+K.k)} (adm : (g.compose h).FreeAdmitted z) : g.FreeAdmitted (h.project z) := by
  unfold FreeAdmitted at adm ⊢
  rwa [compose_project, Function.comp_apply] at adm

/-- A first comparison which keeps the old free domain passes admission on. -/
theorem KeepsFree.admitsThrough {E D K : Endpoint source} {g : Retention E D} (keep : g.KeepsFree)
    (h : Retention D K) : g.AdmitsThrough h :=
  fun _ => Eventually.of_forall fun _ adm => keep _ (compose_admitted adm)

/-- Relations along admitted regimes compose through a second comparison which
holds along its admitted regimes, when admission by the composite passes to it. -/
theorem AlongFree.compose {E D K : Endpoint source} {g : Retention E D} {h : Retention D K}
    {test₁ : Space (D.n+D.k) → Prop} {test₂ : Space (K.n+K.k) → Prop}
    (first : g.AlongFree test₁) (second : h.AlongFree test₂)
    (hh : h.MatchesAlongFree) (transfer : g.AdmitsThrough h) :
    (g.compose h).AlongFree fun z => test₂ z ∧ test₁ (h.project z) := by
  intro W
  have later : ∀ᶠ a in atTop, (g.compose h).FreeAdmitted (W.point a) →
      ∀ᶠ y in 𝓝 (h.project (W.point a)), test₁ y := by
    apply eventually_of_subseq
    intro φ hφ
    by_cases freq : ∃ᶠ a in atTop, (g.compose h).FreeAdmitted (W.point (φ a))
    · obtain ⟨ψ, hψ, adm⟩ := extraction_of_frequently_atTop freq
      let W' := reindex W (φ ∘ ψ) (hφ.comp hψ)
      have near : ∀ᶠ a in atTop, h.project (W'.point a) ∈ D.field.core.realDomain ∧
          ∀ᶠ x in 𝓝 (W'.point a), x ∈ K.field.core.realDomain ∧
            h.project x ∈ D.field.core.realDomain ∧ K.input x = D.input (h.project x) ∧
            h.matchesAt x := by
        filter_upwards [hh W', transfer W'] with a nearA move
        have inside := nearA (move (adm a))
        exact ⟨inside.self_of_nhds.2.1, inside⟩
      obtain ⟨s, _, V, eq⟩ := projected_regime_of W' near
      refine ⟨ψ ∘ s, ?_⟩
      have cmp := first V
      rw [eq] at cmp
      filter_upwards [cmp] with a ha _
      exact ha (compose_admitted (adm (s a)))
    · rw [not_frequently] at freq
      obtain ⟨N, hN⟩ := eventually_atTop.mp freq
      refine ⟨fun a => a + N, Eventually.of_forall fun a adm => ?_⟩
      exact ((hN _ (Nat.le_add_left N a)) adm).elim
  filter_upwards [second W, later, transfer W] with a nearH nearG move adm'
  have pulled := (project_continuous_stage h).continuousAt.eventually (nearG adm')
  filter_upwards [nearH (move adm'), pulled] with z hz gz
  exact ⟨hz, gz⟩

#print axioms identity_passive
#print axioms identity_closedStart
#print axioms ClosedStart.passive
#print axioms identity_sameInsertion_earlier
#print axioms ClosedStart.ancestor
#print axioms StageStart.firstCompared
#print axioms StageStart.starts
#print axioms ClosedStart.starts
#print axioms SlotsAlong.compose
#print axioms SlotsAlong.composed_outputSlot_val
#print axioms AlongFree.on_sequence
#print axioms AlongFree.mono
#print axioms KeepsFree.admitsThrough
#print axioms AlongFree.compose

end Hilbert16.CleanRoom.Retention
