import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.BoundedCompositeStoreFront
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.ComposedRecords
import Hilbert16.CleanRoom.Tools.CompositeMemberReads
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.RaisedRetestedAdmission
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.StoredRecordReads
import Hilbert16.CleanRoom.Tools.VisibleChart
/-! # Bounded readings of a composed member whose replay follows a plain front

When the replay on the realization follows a plain segment without structural
changes, such as the store of a width, the inputs which the front keeps are
those which the replay keeps, and each store of the replay is a store of the
whole at the same place after the front. So the readings of the composed member
hold as for the replay alone.
Source: `05-elimination.tex:84–98,108–118,233–269,598–605,649–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Segment

variable {X J₁ J₂ E : Endpoint source} (S : Segment J₁ J₁ J₂) (G : Segment X J₂ E)
  (r : Retention X J₁) (c : ℕ → ℕ) (init : r.Starts c)

/-- A plain front without structural changes keeps what the segment after it keeps. -/
theorem afterPlain_preserves (quiet : S.changes.filterMap Change.shape = []) (u v : InputPlace) :
    Change.preserves (S.afterPlain G r c init).changes u v ↔ Change.preserves G.changes u v := by
  have split : ∀ cs : List (Change J₁.m J₁.k),
      Change.preserves (S.changes ++ cs) u v ↔ Change.preserves cs u v := by
    intro cs
    unfold Change.preserves
    rw [List.filterMap_append, quiet, List.nil_append]
  rw [afterPlain_changes, split]
  exact Change.preserves_cast _ _ _ _ _

/-- The same through each prefix which ends after the front. -/
theorem afterPlain_preserves_take (quiet : S.changes.filterMap Change.shape = []) (t : ℕ) (u v : InputPlace) :
    Change.preserves ((S.afterPlain G r c init).changes.take (S.changes.length + t)) u v ↔
      Change.preserves (G.changes.take t) u v := by
  have split : ∀ cs : List (Change J₁.m J₁.k),
      Change.preserves (S.changes ++ cs) u v ↔ Change.preserves cs u v := by
    intro cs
    unfold Change.preserves
    rw [List.filterMap_append, quiet, List.nil_append]
  rw [afterPlain_changes, List.take_length_add_append, ← List.map_take, split]
  exact Change.preserves_cast _ _ _ _ _

/-- After the front the changes are those of the segment after it. -/
theorem afterPlain_getElem?_tail (t : ℕ) :
    (S.afterPlain G r c init).changes[S.changes.length + t]? =
      (G.changes[t]?).map (Change.cast S.sameFlag.symm S.sameFree.symm) := by
  rw [afterPlain_changes, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_map]

end Segment

/-- Every added ordinary input of a member of the composed family whose replay
on the realization follows a plain front without structural changes, and is
raised change by change, is a bounded reading at each of its boundaries. -/
theorem Segment.composite_member_boundaryReads_afterPlain {X X' J I' D V' J₁ J₂ K E : Endpoint source}
    (W : Segment X X' D) (storesW : W.StoresRecords)
    (B : Segment D I' V') (passB : B.retention.Passive)
    {q₂ : Retention X' J} (R₂ : Segment X J I') {s σ : ℕ → ℕ}
    (rep : B.retention.ReplayedAlong s q₂ W R₂ σ) (ins : B.retention.sameInsertion q₂)
    (ret₂ : R₂.retention = W.retention.compose q₂)
    {p : Retention J J₁} {out : Retention I' K} (passOut : out.Passive) (same : out.sameInsertion p)
    (front : Segment J₁ J₁ J₂) (quiet : front.changes.filterMap Change.shape = [])
    (G₂ : Segment X J₂ K) (c : ℕ → ℕ) (init : (R₂.retention.compose p).Starts c)
    (hn : J₂.n = J₁.n) {δ : ℕ} {f : Fin J.k ↪o Fin J₂.k}
    (pairs : List.Forall₂ (RaisedReplay source (J₂.n - J.n) δ f) R₂.changes G₂.changes)
    (S : Segment D K E) (ordS : ∀ z, S.retention.ordinary z = out.ordinary (B.retention.ordinary z))
    (readsS : S.BoundaryReads) :
    ((front.afterPlain G₂ (R₂.retention.compose p) c init).extend S.suffix).BoundaryReads := by
  have he : J₂.n - J.n = J₁.n - J.n := by rw [hn]
  have rows : List.Forall₂ (fun c d => ∀ i j,
      Follows Shape.keeps c.shape.toList (.ordinary i) (.ordinary j) →
        Follows Shape.keeps d.shape.toList (.ordinary (J₂.n - J.n + i)) (.ordinary (J₂.n - J.n + j)))
      R₂.changes G₂.changes :=
    pairs.imp fun _ _ h => fun i j old => h.1.keeps_shifted h.2.1 i j old
  refine Segment.composite_member_boundaryReads_of W storesW B passB R₂ rep ins ret₂ passOut same
    (front.afterPlain G₂ (R₂.retention.compose p) c init) rfl ?_ ?_ ?_ S ordS readsS
  · intro x hx
    apply (front.afterPlain_preserves G₂ _ c init quiet _ _).mpr
    exact RaisedRetestedChange.preserves_added_ordinary (pairs.imp fun _ _ h => h.1) (by omega)
  · intro x keepR
    apply (front.afterPlain_preserves G₂ _ c init quiet _ _).mpr
    rw [← he]
    exact Change.preserves_shifted_ordinary rows keepR
  · intro t d l z x stored kept
    obtain ⟨z', hlt, stored', kept'⟩ := raised_replayed_store pairs stored kept
    refine ⟨front.changes.length + t, d + δ, J₂.n - J.n + l, z', ?_, ?_, ?_⟩
    · rw [Segment.afterPlain_changes, List.length_append, List.length_map]
      omega
    · rw [front.afterPlain_getElem?_tail G₂ _ c init t, stored', Option.map_some,
        Change.cast_store_ordinary]
    · apply (front.afterPlain_preserves_take G₂ _ c init quiet t _ _).mpr
      rw [← he]
      exact kept'

#print axioms Segment.afterPlain_preserves
#print axioms Segment.afterPlain_preserves_take
#print axioms Segment.afterPlain_getElem?_tail
#print axioms Segment.composite_member_boundaryReads_afterPlain

end Hilbert16.CleanRoom
