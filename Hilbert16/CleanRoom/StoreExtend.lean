import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
/-! # Continuing an exact hit by a stored calculated scalar -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  (H : StageHistory source Y B)
  (f : PacketFormula (d + 1) n m k) (adm : Stage.wellFormed Y B f)
  (ok : (H.packet f).isSome) (pos : ((H.packet f).get ok).Positive)
  (stored : Stage.canStore Y B f ok)

theorem storeSegment_plain : (H.storeSegment f adm ok pos stored).Plain := ⟨rfl, rfl⟩

theorem storeSegment_structural :
    ∀ (j : ℕ) (c : Change m k), (H.storeSegment f adm ok pos stored).changes[j]? = some c →
      c.Structural := by
  intro j c hc
  have same : c = Change.store f := by
    change [Change.store f][j]? = some c at hc
    rcases j with _ | j
    · exact (Option.some.inj hc).symm
    · simp at hc
  subst same
  trivial

/-- Storing a calculated positive scalar after a segment keeps an
exact hit with admissible changes. The list gains the single store.
Source: `04-calculus.tex:223–241`, `05-elimination.tex:48–58,254–262,687–705`. -/
theorem extend_store {X I : Endpoint source} (V : Segment X I H.endpoint) (hV : V.Hits)
    (valid : ∀ (j : ℕ) (c : Change I.m I.k), V.changes[j]? = some c → V.validChange j c) :
    (V.extend (H.storeSegment f adm ok pos stored)).Hits ∧
    ∀ (j : ℕ) (c : Change I.m I.k),
      (V.extend (H.storeSegment f adm ok pos stored)).changes[j]? = some c →
        (V.extend (H.storeSegment f adm ok pos stored)).validChange j c :=
  ⟨Segment.Hits.extend hV (H.storeSegment_hits f adm ok pos stored)
      (H.storeSegment_plain f adm ok pos stored),
    Segment.extend_valid V _ valid (H.storeSegment_structural f adm ok pos stored)⟩

#print axioms storeSegment_plain
#print axioms storeSegment_structural
#print axioms extend_store

end Hilbert16.CleanRoom.StageHistory
