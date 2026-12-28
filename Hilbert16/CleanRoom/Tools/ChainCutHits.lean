import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.ComposedHits
import Hilbert16.CleanRoom.Tools.ExactReplayCutNear
import Hilbert16.CleanRoom.Tools.RestrictionCofinalRoomNear
import Hilbert16.CleanRoom.Tools.RestrictionRetested
/-! # A final cut on which a member reads through a chain of calculations

A member followed by a calculation of a smaller family reads the original chart,
along the regimes of its final chart, through the map of a chain of completed
calculations applied to the readings of the smaller member. A selected product
cut of the final chart turns this into an equality on the whole cut, with the
clock of the chain. When the calculations of the chain and the smaller member,
cut, hit their old charts, the member, cut, hits the original chart: its input
is the input of the chain read through the cut smaller member.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:35–48,383–400,618–649,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X Y I J E : Endpoint source}

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A member which reads the original chart through a map of the old chart of the
smaller member, along the regimes of its final chart, reads it so on a selected
product cut of that chart, with the clock read through the cut. The selection
is a shift of the clock, and the cut contains a fixed ball about the selected
anchors. -/
theorem chain_cut_near (V : Segment X I J) (S : Segment Y J E)
    (Φ : Space (Y.n + Y.k) → Space (X.n + X.k)) (ι : ℕ → ℕ)
    (map : ∀ W : PacketRegimeWitness E.field.core, ∀ᶠ a in atTop,
      V.input (S.atStart (W.point a)) = Φ (S.input (W.point a)))
    (clock : ∀ᶠ a in atTop, (V.extend S.suffix).index a = (ι ∘ S.index) a) :
    ∃ (t : ℕ → ℕ) (ht : StrictMono t) (U : Set (Space E.n)) (W : Set (Space E.k))
      (cut : Stage.cuttable E.slots U W) (keeps : ∀ a, E.anchors.point (t a) ∈ productSet U W),
      (∀ x ∈ (E.selectedCut ht cut keeps).endpoint.field.core.realDomain,
        V.input ((S.extend (E.readingSegment ht cut keeps)).atStart x) =
          Φ ((S.extend (E.readingSegment ht cut keeps)).input x)) ∧
      (V.extend (S.extend (E.readingSegment ht cut keeps)).suffix).index =
        ι ∘ (S.extend (E.readingSegment ht cut keeps)).index ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ᶠ a in atTop, ∀ x ∈ E.field.core.realDomain,
        dist x (E.anchors.point (t a)) < ε → x ∈ productSet U W) ∧
      ∃ N : ℕ, ∀ a, t a = a + N := by
  obtain ⟨N,U,W,cut,points,all,ε,hε,near⟩ :=
    E.cofinal_product_room_near (fun x => V.input (S.atStart x) = Φ (S.input x)) map
  obtain ⟨M,tail⟩ := eventually_atTop.mp clock
  let t (a : ℕ) := a + max N M
  have ht : StrictMono t := fun _ _ hab => Nat.add_lt_add_right hab _
  have keeps (a : ℕ) : E.anchors.point (t a) ∈ productSet U W := by
    have eq : t a - N + N = t a := by
      have := le_max_left N M
      dsimp [t]
      omega
    simpa only [eq] using points (t a - N)
  let T := E.readingSegment ht cut keeps
  let E' := (E.selectedCut ht cut keeps).endpoint
  let S' := S.extend T
  have read := (E.readingSegment_maps ht cut keeps).1
  have tick := (E.readingSegment_maps ht cut keeps).2
  have map' : ∀ x ∈ E'.field.core.realDomain,
      V.input (S'.atStart x) = Φ (S'.input x) := by
    intro x hx
    rw [Segment.extend_atStart,Segment.extend_input,Function.comp_apply,Function.comp_apply,read]
    exact all x hx
  have clock' : (V.extend S'.suffix).index = ι ∘ S'.index := by
    funext a
    have eq : (V.extend S'.suffix).index a = (V.extend S.suffix).index (t a) := by
      rw [Segment.extend_index,Segment.extend_index]
      change V.index (J.indexAt E' (S.earlier.trans T.earlier) a) =
        V.index (J.indexAt E S.earlier (t a))
      rw [Endpoint.indexAt_trans S.earlier T.earlier,Function.comp_apply,tick]
    rw [eq,tail _ (by have := le_max_right N M; dsimp [t]; omega),Function.comp_apply,
      Segment.extend_index,Function.comp_apply,tick]
    rfl
  refine ⟨t,ht,U,W,cut,keeps,map',clock',⟨ε,hε,?_⟩,max N M,fun _ => rfl⟩
  let v (a : ℕ) := t a - N
  have vStrict : StrictMono v := by
    intro a b hab
    dsimp [v,t]
    omega
  filter_upwards [vStrict.tendsto_atTop.eventually near] with a ha x hx hd
  have time : v a + N = t a := by
    have h := le_max_left N M
    dsimp [v,t]
    omega
  exact ha x hx (by rwa [time])

variable {I₁ D I₂ G : Endpoint source}

/-- A calculation which reads the original chart through two completed
calculations in succession and a third one on its own final chart hits the
original chart, when the three hit their old charts and the names of the
calculation are read through them. -/
theorem Hits.of_composed₃ (C : Segment X I E) (hitsC : C.Hits) (S₁ : Segment E I₁ D) (hitsS₁ : S₁.Hits)
    (S₂ : Segment D I₂ G) (hitsS₂ : S₂.Hits) (V : Segment X J G)
    (map : ∀ x ∈ G.field.core.realDomain, V.input x = C.input (S₁.input (S₂.input x)))
    (clock : V.index = C.index ∘ S₁.index ∘ S₂.index)
    (nodes : ∀ i, V.oldNode i = S₂.oldNode (S₁.oldNode (C.oldNode i)))
    (frees : ∀ j, V.oldFree j = S₂.oldFree (S₁.oldFree (C.oldFree j)))
    (names : ∀ (i : Fin (X.d+1)) (h : X.d ≤ G.d),
      (V.outputSlot i h).val =
        (S₂.outputSlot (S₁.outputSlot (C.outputSlot i hitsC.slots) hitsS₁.slots) hitsS₂.slots).val) :
    V.Hits := by
  refine
    { slots := hitsC.slots.trans (hitsS₁.slots.trans hitsS₂.slots)
      analytic := ?_
      inside := ?_
      current := ?_
      explicit := ?_
      values := ?_
      strict := ?_
      exact_hit := ?_ }
  · intro x hx
    have near : (C.input ∘ S₁.input ∘ S₂.input) =ᶠ[𝓝 x] V.input := by
      filter_upwards [G.field.core.realDomain_open.mem_nhds hx] with y hy
      exact (map y hy).symm
    have inner : AnalyticAt ℝ (S₁.input ∘ S₂.input) x :=
      (hitsS₁.analytic _ (hitsS₂.inside hx)).comp (hitsS₂.analytic x hx)
    have outer : AnalyticAt ℝ (C.input ∘ (S₁.input ∘ S₂.input)) x :=
      AnalyticAt.comp (f := S₁.input ∘ S₂.input) (hitsC.analytic _ (hitsS₁.inside (hitsS₂.inside hx))) inner
    exact outer.congr near
  · intro x hx
    rw [map x hx]
    exact hitsC.inside (hitsS₁.inside (hitsS₂.inside hx))
  · intro x hx i
    rw [nodes,hitsS₂.current x hx,hitsS₁.current _ (hitsS₂.inside hx),map x hx]
    exact hitsC.current _ (hitsS₁.inside (hitsS₂.inside hx)) i
  · intro x hx j
    rw [map x hx,frees,hitsC.explicit _ (hitsS₁.inside (hitsS₂.inside hx)) j,
      hitsS₁.explicit _ (hitsS₂.inside hx) (C.oldFree j)]
    exact hitsS₂.explicit x hx (S₁.oldFree (C.oldFree j))
  · intro i x hx
    have slot : V.outputSlot i (hitsC.slots.trans (hitsS₁.slots.trans hitsS₂.slots)) =
        S₂.outputSlot (S₁.outputSlot (C.outputSlot i hitsC.slots) hitsS₁.slots) hitsS₂.slots :=
      Fin.ext (names i _)
    rw [slot,hitsS₂.values _ x hx,hitsS₁.values _ _ (hitsS₂.inside hx),map x hx]
    exact hitsC.values i _ (hitsS₁.inside (hitsS₂.inside hx))
  · rw [clock]
    exact hitsC.strict.comp (hitsS₁.strict.comp hitsS₂.strict)
  · intro a
    rw [map _ (G.anchors.admissible a),hitsS₂.exact_hit,hitsS₁.exact_hit,hitsC.exact_hit,clock]
    rfl

#print axioms chain_cut_near
#print axioms Hits.of_composed₃

end Hilbert16.CleanRoom.Segment
