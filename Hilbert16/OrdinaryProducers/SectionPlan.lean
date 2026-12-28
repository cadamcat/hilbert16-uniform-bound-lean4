import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryProducers.SectionCore
import Hilbert16.OrdinaryProducers.SectionPullback
import Hilbert16.OrdinaryProducers.SectionRequest
/-!
# Planned requests along the ordinary zero section

The raw child sets do not change when the ordinary section removes one
coordinate. A planned request in the old dimension therefore pulls back:
the working request is the preimage already constructed, and each finite
prefix truncation is the same cutoff and the same child set.
-/

noncomputable section

namespace Hilbert16.OrdinaryProducers

open Hilbert16.Blueprint

variable {m n k : ℕ}

/-- The same finite child set, read on the pulled-back raw tree. -/
def pullbackPrefixTruncation {n : ℕ} {T : PacketTree m (n + 1) 0}
    {sign : Bool} {j : Fin m} {α : Space j.val} {M : ℝ}
    (P : PrefixTruncation T sign j α M) :
    PrefixTruncation (pullbackTree T) sign j α M where
  cutoff := P.cutoff
  deeper := P.deeper
  terms := P.terms
  exact_terms := by
    intro a
    simpa [pullbackTree] using P.exact_terms a

theorem pullbackCore_tree {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F (n + 1) 0) :
    (pullbackCore C).tree = pullbackTree C.tree := rfl

theorem pullbackCore_background_tree {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F (n + 1) 0) (l : Fin m) :
    ((pullbackCore C).backgroundAtlas l).tree =
      pullbackTree (C.backgroundAtlas l).tree := rfl

/-- Pull an old planned request back to the lower ordinary dimension. -/
def pullbackPlannedRequest {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F (n + 1) 0)
    (R : PacketRequest m n k (0 : Space n))
    (P : PlannedPacketRequest C (thickenPacketRequest R)) :
    PlannedPacketRequest (pullbackCore C) R where
  working := pullbackPacketRequest P.working
  refines := pullback_refines_of_thicken R P.working P.refines
  comparisons := P.comparisons
  comparisons_clockFree := P.comparisons_clockFree
  buffer_requests := by
    simpa [pullbackPacketRequest, thickenPacketRequest] using P.buffer_requests
  safe_interval := by
    simpa [pullbackPacketRequest, thickenPacketRequest] using P.safe_interval
  collar_window := by
    simpa [pullbackPacketRequest, thickenPacketRequest] using P.collar_window
  truncation := by
    intro t ht
    exact pullbackPrefixTruncation
      (P.truncation t (by simpa [pullbackPacketRequest] using ht))
  truncation_terms := by
    intro t ht a ha
    exact P.truncation_terms t (by simpa [pullbackPacketRequest] using ht) a ha
  child_use := by
    intro t ht a ha
    have htold : t ∈ P.working.transitions := by
      simpa [pullbackPacketRequest] using ht
    have haold : a ∈ (P.truncation t htold).terms := by
      simpa [pullbackPrefixTruncation] using ha
    simpa [pullbackPacketRequest] using P.child_use t htold a haold
  backgroundTruncation := by
    intro l sign j t ht matchAt
    exact pullbackPrefixTruncation
      (P.backgroundTruncation l sign j t (by simpa [pullbackPacketRequest] using ht) matchAt)
  backgroundTruncation_terms := by
    intro l sign j t ht matchAt a ha
    exact P.backgroundTruncation_terms l sign j t (by simpa [pullbackPacketRequest] using ht) matchAt a ha
  background_child_use := by
    intro l sign j t ht matchAt a ha
    have htold : t ∈ P.working.transitions := by
      simpa [pullbackPacketRequest] using ht
    have haold : a ∈ (P.backgroundTruncation l sign j t htold matchAt).terms := by
      simpa [pullbackPrefixTruncation] using ha
    simpa [pullbackPacketRequest] using P.background_child_use l sign j t htold matchAt a haold

#print axioms pullbackPrefixTruncation
#print axioms pullbackCore_tree
#print axioms pullbackCore_background_tree
#print axioms pullbackPlannedRequest

end Hilbert16.OrdinaryProducers
