import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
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
import Hilbert16.CleanRoom.Tools.RestrictionCofinalRoom
import Hilbert16.CleanRoom.Tools.RestrictionReplayTail
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RestrictionTailRoom
/-! # Exact composition with the actual final product cut -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X Y I I₀ J E : Endpoint source}

/-- Choose the final common product domain with its actual cuttable
fields and selected clock. This keeps the paired coefficient arrays
and the exact real readings available in their original coordinates. -/
structure ExactReplayCut (B : Segment X I₀ Y) (V : Segment X I J) (S : Segment Y J E) where
  selector : ℕ → ℕ
  strict : StrictMono selector
  ordinary : Set (Space E.n)
  free : Set (Space E.k)
  cut : Stage.cuttable E.slots ordinary free
  points : ∀ a, E.anchors.point (selector a) ∈ productSet ordinary free
  input_eq : ∀ x ∈ (E.selectedCut strict cut points).endpoint.field.core.realDomain,
    V.input ((S.extend (E.readingSegment strict cut points)).atStart x) =
      B.input ((S.extend (E.readingSegment strict cut points)).input x)
  clock_eq : (V.extend (S.extend (E.readingSegment strict cut points)).suffix).index =
    B.index ∘ (S.extend (E.readingSegment strict cut points)).index

namespace ExactReplayCut
variable {B : Segment X I₀ Y} {V : Segment X I J} {S : Segment Y J E}
  (R : ExactReplayCut B V S)

def D := (E.selectedCut R.strict R.cut R.points).endpoint

def tail : Segment E E R.D := E.readingSegment R.strict R.cut R.points

theorem hits : R.tail.Hits := E.readingSegment_hits R.strict R.cut R.points

theorem plain : R.tail.Plain := E.readingSegment_plain R.strict R.cut R.points

theorem valid (j : ℕ) (c : Change E.m E.k) (hc : R.tail.changes[j]? = some c) :
    R.tail.validChange j c := by
  change ([.select, .narrow R.ordinary R.free] : List (Change E.m E.k))[j]? = some c at hc
  have mem := List.mem_of_getElem? hc
  rcases List.mem_cons.mp mem with rfl | rest
  · trivial
  · obtain rfl := List.mem_singleton.mp rest
    trivial

end ExactReplayCut

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected common room includes the actual cut rather than
forgetting the cut after producing its input and clock equalities. -/
theorem cofinal_replay_cut (B : Segment X I₀ Y) (V : Segment X I J) (S : Segment Y J E)
    (map : ∀ W : PacketRegimeWitness E.field.core, ∀ᶠ a in atTop,
      V.input (S.atStart (W.point a)) = B.input (S.input (W.point a)))
    (clock : ∀ᶠ a in atTop, (V.extend S.suffix).index a = (B.index ∘ S.index) a) :
    Nonempty (ExactReplayCut B V S) := by
  obtain ⟨N,U,W,cut,points,all⟩ := E.cofinal_product_room (fun x => V.input (S.atStart x) = B.input (S.input x)) map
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
  exact ⟨⟨t,ht,U,W,cut,keeps,map',clock'⟩⟩

#print axioms cofinal_replay_cut

end Hilbert16.CleanRoom.Segment
