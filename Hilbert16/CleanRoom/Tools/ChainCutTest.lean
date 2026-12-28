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
import Hilbert16.CleanRoom.Tools.ChainCutHits
import Hilbert16.CleanRoom.Tools.RestrictionCofinalRoomNear
import Hilbert16.CleanRoom.Tools.RestrictionRetested
/-! # A final cut on which a member reads through a chain, with a further test

The selected product cut of the final chart on which a member reads through a
chain of calculations can be chosen so that any further test which holds along
the regimes of the final chart holds on the whole cut: the cut is chosen for
the test, and the reading through the chain is read off the test.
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
smaller member wherever a test holds, the test holding along the regimes of its
final chart, reads it so on a selected product cut of that chart on which the
test holds, with the clock read through the cut. -/
theorem chain_cut_near_test (V : Segment X I J) (S : Segment Y J E)
    (Φ : Space (Y.n + Y.k) → Space (X.n + X.k)) (ι : ℕ → ℕ) (test : Space (E.n + E.k) → Prop)
    (along : ∀ W : PacketRegimeWitness E.field.core, ∀ᶠ a in atTop, test (W.point a))
    (imp : ∀ x, test x → V.input (S.atStart x) = Φ (S.input x))
    (clock : ∀ᶠ a in atTop, (V.extend S.suffix).index a = (ι ∘ S.index) a) :
    ∃ (t : ℕ → ℕ) (ht : StrictMono t) (U : Set (Space E.n)) (W : Set (Space E.k))
      (cut : Stage.cuttable E.slots U W) (keeps : ∀ a, E.anchors.point (t a) ∈ productSet U W),
      (∀ x ∈ (E.selectedCut ht cut keeps).endpoint.field.core.realDomain,
        test ((E.readingSegment ht cut keeps).atStart x)) ∧
      (∀ x ∈ (E.selectedCut ht cut keeps).endpoint.field.core.realDomain,
        V.input ((S.extend (E.readingSegment ht cut keeps)).atStart x) =
          Φ ((S.extend (E.readingSegment ht cut keeps)).input x)) ∧
      (V.extend (S.extend (E.readingSegment ht cut keeps)).suffix).index =
        ι ∘ (S.extend (E.readingSegment ht cut keeps)).index ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ᶠ a in atTop, ∀ x ∈ E.field.core.realDomain,
        dist x (E.anchors.point (t a)) < ε → x ∈ productSet U W) ∧
      ∃ N : ℕ, ∀ a, t a = a + N := by
  obtain ⟨N,U,W,cut,points,all,ε,hε,near⟩ :=
    E.cofinal_product_room_near test along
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
    exact imp x (all x hx)
  have test' : ∀ x ∈ E'.field.core.realDomain, test (T.atStart x) := by
    intro x hx
    rw [read]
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
  refine ⟨t,ht,U,W,cut,keeps,test',map',clock',⟨ε,hε,?_⟩,max N M,fun _ => rfl⟩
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

#print axioms chain_cut_near_test

end Hilbert16.CleanRoom.Segment
