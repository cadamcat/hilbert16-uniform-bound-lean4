import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedHistoryHeldCuts
/-!
# Held demands of the selected displayed successor

Source: 03-separation.tex:106–112,132–147; 04-calculus.tex:34–39,101–109,291–313.
-/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

/-- The next native request combines the old items with the new prepared
source, over the latter's numerical controls and ordinary room. -/
def displayedNextBaseRequest (Q R'_src : PacketRequest m n k b) :
    PacketRequest m n k b :=
  { R'_src with
    labels := Q.labels ∪ R'_src.labels
    domainUses := Q.domainUses ++ R'_src.domainUses
    transitions := Q.transitions ++ R'_src.transitions
    derivatives := Q.derivatives ∪ R'_src.derivatives
    derivatives_sublist := Q.derivatives_sublist.union R'_src.derivatives_sublist
    ordinaryDomainRequirements := Q.ordinaryDomainRequirements ++ R'_src.ordinaryDomainRequirements }

/-- Repeating the old native items and increasing a numerical control leaves
all demands at its held joins covered. -/
theorem displayedNextBaseRequest_held {Q R : PacketRequest m n k b}
    (kept : HeldDemandsKept Q R) (weight : ℝ) :
    HeldDemandsKept Q ((displayedNextBaseRequest Q R).raiseSideWeight weight) := by
  classical
  obtain ⟨words, ⟨labels, uses, normalizations, transitions, earlier⟩, entries⟩ := kept
  refine ⟨fun held => Finset.union_subset Finset.Subset.rfl (words held), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j held x listed touches
    exact (Finset.mem_union.mp listed).elim id (fun new => labels j held x new touches)
  · intro j held u used touches
    exact (List.mem_append.mp used).elim id (fun new => uses j held u new touches)
  · exact normalizations
  · intro j held t selected touches fresh
    exact transitions j held t ((List.mem_append.mp selected).resolve_left fresh) touches fresh
  · intro j held t selected before
    exact (List.mem_append.mp selected).elim id (fun new => earlier j held t new before)
  · intro j held
    obtain ⟨labelEntries, useEntries, transitionEntries⟩ := entries j held
    refine ⟨?_, ?_, ?_⟩
    · intro x listed fresh
      exact labelEntries x ((Finset.mem_union.mp listed).resolve_left fresh) fresh
    · intro u used fresh
      exact useEntries u ((List.mem_append.mp used).resolve_left fresh) fresh
    · intro t selected fresh
      exact transitionEntries t ((List.mem_append.mp selected).resolve_left fresh) fresh

#print axioms displayedNextBaseRequest_held

end Hilbert16.ExponentialMonomial
