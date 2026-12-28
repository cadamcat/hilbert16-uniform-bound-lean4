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
import Hilbert16.CleanRoom.Tools.ExactReplayCut
import Hilbert16.CleanRoom.Tools.RestrictionCofinalRoomNear
import Hilbert16.CleanRoom.Tools.RestrictionRetested
/-! # Exact composition on a cut retaining the terminal power room -/
set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X Y I I₀ J E : Endpoint source}

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected common room includes the actual cut rather than
forgetting the cut after producing its input and clock equalities. The
selection of the cut is a shift of the clock. -/
theorem cofinal_replay_cut_near_shift (B : Segment X I₀ Y) (V : Segment X I J) (S : Segment Y J E)
    (map : ∀ W : PacketRegimeWitness E.field.core, ∀ᶠ a in atTop,
      V.input (S.atStart (W.point a)) = B.input (S.input (W.point a)))
    (clock : ∀ᶠ a in atTop, (V.extend S.suffix).index a = (B.index ∘ S.index) a) :
    ∃ (R : ExactReplayCut B V S) (ε : ℝ), 0 < ε ∧ (∀ᶠ a in atTop, ∀ x ∈ E.field.core.realDomain,
      dist x (E.anchors.point (R.selector a)) < ε → x ∈ productSet R.ordinary R.free) ∧
      ∃ N : ℕ, ∀ a, R.selector a = a + N := by
  obtain ⟨N,U,W,cut,points,all,ε,hε,near⟩ := E.cofinal_product_room_near (fun x => V.input (S.atStart x) = B.input (S.input x)) map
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
      V.input (S'.atStart x) = B.input (S'.input x) := by
    intro x hx
    rw [Segment.extend_atStart,Segment.extend_input,Function.comp_apply,Function.comp_apply,read]
    exact all x hx
  have clock' : (V.extend S'.suffix).index = B.index ∘ S'.index := by
    funext a
    have eq : (V.extend S'.suffix).index a = (V.extend S.suffix).index (t a) := by
      rw [Segment.extend_index,Segment.extend_index]
      change V.index (J.indexAt E' (S.earlier.trans T.earlier) a) =
        V.index (J.indexAt E S.earlier (t a))
      rw [Endpoint.indexAt_trans S.earlier T.earlier,Function.comp_apply,tick]
    rw [eq,tail _ (by have := le_max_right N M; dsimp [t]; omega),Function.comp_apply,
      Segment.extend_index,Function.comp_apply,tick]
    rfl
  refine ⟨⟨t,ht,U,W,cut,keeps,map',clock'⟩,ε,hε,?_,max N M,fun _ => rfl⟩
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

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected common room includes the actual cut rather than
forgetting the cut after producing its input and clock equalities. -/
theorem cofinal_replay_cut_near (B : Segment X I₀ Y) (V : Segment X I J) (S : Segment Y J E)
    (map : ∀ W : PacketRegimeWitness E.field.core, ∀ᶠ a in atTop,
      V.input (S.atStart (W.point a)) = B.input (S.input (W.point a)))
    (clock : ∀ᶠ a in atTop, (V.extend S.suffix).index a = (B.index ∘ S.index) a) :
    ∃ (R : ExactReplayCut B V S) (ε : ℝ), 0 < ε ∧ ∀ᶠ a in atTop, ∀ x ∈ E.field.core.realDomain,
      dist x (E.anchors.point (R.selector a)) < ε → x ∈ productSet R.ordinary R.free := by
  obtain ⟨R,ε,hε,near,_⟩ := cofinal_replay_cut_near_shift B V S map clock
  exact ⟨R,ε,hε,near⟩

#print axioms cofinal_replay_cut_near_shift
#print axioms cofinal_replay_cut_near

end Hilbert16.CleanRoom.Segment
