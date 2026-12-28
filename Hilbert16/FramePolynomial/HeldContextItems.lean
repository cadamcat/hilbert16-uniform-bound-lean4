import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.FiniteRequestUnion
set_option autoImplicit false

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint
open Hilbert16.OwningSymbols (unionReq)

variable {m n k : ℕ} {b : Space n}

private theorem entryPrefixes_mono_old {S O Q : PacketRequest m n k b}
    (refines : S.Refines O) (joins : O.retainedJoins ⊆ S.retainedJoins)
    (held : HeldEntryPrefixes S Q) : HeldEntryPrefixes O Q := by
  intro j joined
  obtain ⟨labels, uses, transitions⟩ := held j (joins joined)
  refine ⟨?_, ?_, ?_⟩
  · intro x new fresh deeper
    exact refines.1 (labels x new (fun old => fresh (refines.1 old)) deeper)
  · intro u new fresh owned later
    exact (uses u new (fun old => fresh (refines.2.2.2.1 u old)) owned later).imp
      id (fun old => refines.1 old)
  · intro t new fresh deeper
    exact refines.1 (transitions t new
      (fun old => fresh (refines.2.2.2.2.2.2.1 t old)) deeper)

/-- The output's already announced items are present in its refining context.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:291–313. -/
theorem heldDemandsKept_of_frameOverlay {S O R : PacketRequest m n k b}
    (refines : S.Refines O) (kept : HeldDemandsKept (S.frameOverlay O) R) :
    HeldDemandsKept O R := by
  have entries := entryPrefixes_mono_old (PacketRequest.frameOverlay_refines_right refines)
    Finset.Subset.rfl kept.entries
  obtain ⟨labels, _, words, uses, _, _, transitions, normalizations, _, _, _, _, _, _⟩ := refines
  refine ⟨fun nonempty => (kept.1 nonempty).trans words, ⟨?_, ?_, ?_, ?_, ?_⟩, entries⟩
  · intro j hj l mem touches
    exact labels (kept.2.labels j hj l mem touches)
  · intro j hj u mem touches
    exact uses u (kept.2.uses j hj u mem touches)
  · intro j hj r mem
    exact (kept.2.normalizations j hj r mem).imp (fun old => normalizations old) id
  · intro j hj t mem touches fresh
    exact labels (kept.2.transitions j hj t mem touches (fun h => fresh (transitions t h)))
  · intro j hj t mem earlier
    exact transitions t (kept.2.earlierTransitions j hj t mem earlier)

/-- Taking the union of two requests whose held demands are covered preserves
that coverage on the same context. Source: 03-separation.tex:132–147,191–205. -/
theorem heldDemandsKept_union {O R B : PacketRequest m n k b}
    (request : HeldDemandsKept O R) (prepared : HeldDemandsKept O B) :
    HeldDemandsKept O (unionReq R B) := by
  classical
  have entries : HeldEntryPrefixes O (unionReq R B) := by
    intro j joined
    obtain ⟨outputLabels, outputUses, outputTransitions⟩ := request.entries j joined
    obtain ⟨baseLabels, baseUses, baseTransitions⟩ := prepared.entries j joined
    refine ⟨?_, ?_, ?_⟩
    · intro x new fresh deeper
      exact (Finset.mem_union.mp new).elim
        (fun output => outputLabels x output fresh deeper)
        (fun base => baseLabels x base fresh deeper)
    · intro u new fresh owned later
      exact (List.mem_append.mp new).elim
        (fun output => outputUses u output fresh owned later)
        (fun base => baseUses u base fresh owned later)
    · intro t new fresh deeper
      exact (List.mem_append.mp new).elim
        (fun output => outputTransitions t output fresh deeper)
        (fun base => baseTransitions t base fresh deeper)
  refine ⟨fun nonempty => Finset.union_subset (request.1 nonempty) (prepared.1 nonempty),
    ⟨?_, ?_, ?_, ?_, ?_⟩, entries⟩
  · intro j hj l mem touches
    rcases Finset.mem_union.mp mem with old | new
    · exact request.2.labels j hj l old touches
    · exact prepared.2.labels j hj l new touches
  · intro j hj u mem touches
    rcases List.mem_append.mp mem with old | new
    · exact request.2.uses j hj u old touches
    · exact prepared.2.uses j hj u new touches
  · intro j hj r mem
    exact (Finset.mem_union.mp mem).elim (request.2.normalizations j hj r)
      (prepared.2.normalizations j hj r)
  · intro j hj t mem touches fresh
    rcases List.mem_append.mp mem with old | new
    · exact request.2.transitions j hj t old touches fresh
    · exact prepared.2.transitions j hj t new touches fresh
  · intro j hj t mem earlier
    rcases List.mem_append.mp mem with old | new
    · exact request.2.earlierTransitions j hj t old earlier
    · exact prepared.2.earlierTransitions j hj t new earlier

/-- All the source items of a frame continuation are covered when both the
output and its prepared contribution are covered at the selected context.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:291–313. -/
theorem heldDemandsKept_contextUnion {S O R B : PacketRequest m n k b}
    (refines : S.Refines O) (request : HeldDemandsKept (S.frameOverlay O) R)
    (prepared : HeldDemandsKept O B) :
    HeldDemandsKept O (unionReq O (unionReq R B)) := by
  have self : HeldDemandsKept O O := by
    refine ⟨WordsKept.of_subset Finset.Subset.rfl,
      ⟨fun _ _ _ mem _ => mem, fun _ _ _ mem _ => mem, fun _ _ _ mem => Or.inl mem,
        fun _ _ _ mem _ fresh => (fresh mem).elim, fun _ _ _ mem _ => mem⟩, ?_⟩
    intro j joined
    exact ⟨fun _ mem fresh => (fresh mem).elim, fun _ mem fresh => (fresh mem).elim,
      fun _ mem fresh => (fresh mem).elim⟩
  exact heldDemandsKept_union self
    (heldDemandsKept_union (heldDemandsKept_of_frameOverlay refines request) prepared)

/-- When adding the later output and its preparation, the earlier
joins receive only the context's own transitions. The ordinary room
and angular restrictions do not enter this assertion.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem frameUnion_keepsJoinedTransitions {S O R B : PacketRequest m n k b}
    (hSO : S.Refines O) (later : LaterRequestExtension (S.frameOverlay O) R)
    (kept : O.KeepsJoinedTransitions B) :
    ∀ t ∈ O.transitions ++ (R.transitions ++ B.transitions),
      t.band ∈ O.retainedJoins → t ∈ O.transitions := by
  intro t ht hj
  rcases List.mem_append.mp ht with old | added
  · exact old
  rcases List.mem_append.mp added with requested | prepared
  · exact hSO.2.2.2.2.2.2.1 t (later.2.2.2.2.2.2 t requested hj)
  exact kept t prepared hj

/-- A selected library renewal uses the items paid by its previous
preparation. The native context has exactly its previous retained joins.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:291–313. -/
theorem frameLibraryPreparation_heldInContext {S O Q : PacketRequest m n k b}
    (prepared : S.Refines O) (joins : O.retainedJoins = S.retainedJoins)
    (held : HeldDemandsKept S Q) : HeldDemandsKept O Q := by
  apply heldDemandsKept_of_frameOverlay prepared
  refine ⟨fun nonempty => held.1 (joins ▸ nonempty), ⟨?_, ?_, ?_, ?_, ?_⟩,
    fun j joined => held.entries j (joins ▸ joined)⟩
  · intro j joined
    exact held.2.labels j (joins ▸ joined)
  · intro j joined
    exact held.2.uses j (joins ▸ joined)
  · intro j joined
    exact held.2.normalizations j (joins ▸ joined)
  · intro j joined
    exact held.2.transitions j (joins ▸ joined)
  · intro j joined
    exact held.2.earlierTransitions j (joins ▸ joined)

/-- If both selected preparations renew at the same joins, their finite
union pays the renewed items of both preparations.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:291–313. -/
theorem frameLibraryPreparation_unionHeld {P S Q T : PacketRequest m n k b}
    (joins : P.retainedJoins = S.retainedJoins)
    (left : HeldDemandsKept P Q) (right : HeldDemandsKept S T) :
    HeldDemandsKept (unionReq P S) (unionReq Q T) := by
  have leftJoins : (unionReq P S).retainedJoins = P.retainedJoins := by
    change P.retainedJoins ∪ S.retainedJoins = P.retainedJoins
    rw [← joins, Finset.union_self]
  have rightJoins : (unionReq P S).retainedJoins = S.retainedJoins := leftJoins.trans joins
  exact heldDemandsKept_union
    (frameLibraryPreparation_heldInContext (Hilbert16.OwningSymbols.unionReq_refines_left P S)
      leftJoins left)
    (frameLibraryPreparation_heldInContext (Hilbert16.OwningSymbols.unionReq_refines_right P S)
      rightJoins right)

#print axioms frameLibraryPreparation_heldInContext
#print axioms frameLibraryPreparation_unionHeld

#print axioms heldDemandsKept_contextUnion

end Hilbert16.FramePolynomial
