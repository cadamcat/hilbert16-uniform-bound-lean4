import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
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
import Hilbert16.CleanRoom.Through
import Hilbert16.CleanRoom.Tools.RestrictionCofinalRoom
import Hilbert16.CleanRoom.Tools.RestrictionReplayFields
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RestrictionTailRoom
/-! # Exact composition on a selected common final room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X Y I I₀ J E : Endpoint source}

/-- A completed matched replay with a final cofinal selection and cut.
The retained input map and the entire clock are exact on the resulting
chart, so the same comparison can be used by any subsequent output. -/
structure ExactReplayTail (B : Segment X I₀ Y) (V : Segment X I J) (S : Segment Y J E) where
  D : Endpoint source
  tail : Segment E E D
  plain : tail.Plain
  hits : tail.Hits
  dimension : D.n = E.n
  validTail : ∀ j c, tail.changes[j]? = some c → tail.validChange j c
  input_eq : ∀ x ∈ D.field.core.realDomain,
    V.input ((S.extend tail).atStart x) = B.input ((S.extend tail).input x)
  clock_eq : (V.extend (S.extend tail).suffix).index = B.index ∘ (S.extend tail).index
  through : E.history.Through → D.history.Through
  zero : ∀ i : Fin (E.d+1), (E.slots i).core.tree.array.IsZero →
    (D.slots (tail.outputSlot i hits.slots)).core.tree.array.IsZero

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The matching room and clock are made exact by selecting and
restricting the completed suffix. -/
theorem cofinal_replay_tail (B : Segment X I₀ Y) (V : Segment X I J) (S : Segment Y J E)
    (map : ∀ W : PacketRegimeWitness E.field.core, ∀ᶠ a in atTop,
      V.input (S.atStart (W.point a)) = B.input (S.input (W.point a)))
    (clock : ∀ᶠ a in atTop, (V.extend S.suffix).index a = (B.index ∘ S.index) a) :
    Nonempty (ExactReplayTail B V S) := by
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
  have hitT := E.readingSegment_hits ht cut keeps
  have read := (E.readingSegment_maps ht cut keeps).1
  have tick := (E.readingSegment_maps ht cut keeps).2
  have valid : ∀ j c, T.changes[j]? = some c → T.validChange j c := by
    intro j c hc
    change ([.select, .narrow U W] : List (Change E.m E.k))[j]? = some c at hc
    have mem := List.mem_of_getElem? hc
    rcases List.mem_cons.mp mem with rfl | rest
    · trivial
    · obtain rfl := List.mem_singleton.mp rest
      trivial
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
  exact ⟨⟨E',T,E.readingSegment_plain ht cut keeps,hitT,rfl,valid,map',clock',
    E.selectedCut_through ht cut keeps,fun i h => E.selectedCut_zero ht cut keeps i h⟩⟩

#print axioms cofinal_replay_tail

end Hilbert16.CleanRoom.Segment
