import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.PacketCalculus.PolynomialSourceEntries
import Hilbert16.OwningSymbols.Pending.HeldEntryPrefixesJoin
import Hilbert16.PacketCalculus.Pending.PolyMapShape
/-! # Entering prefixes at a selected polynomial continuation

Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The selected common operand room retains the entering prefixes of its
caller and of each actual operand preparation. -/
theorem joinPreparedRequests_ownedEntryPrefixes {R Q : PacketRequest m n k b}
    {old new : Fin s → PacketRequest m n k b}
    (kept : HeldOwnedEntryPrefixes R Q) (joins : ∀ i, (old i).retainedJoins = R.retainedJoins)
    (part : ∀ i, HeldOwnedEntryPrefixes (old i) (new i)) :
    HeldOwnedEntryPrefixes (joinPreparedRequests R old) (joinPreparedRequests Q new) := by
  intro j joined
  obtain ⟨labels, uses, transitions⟩ := kept j joined
  refine ⟨?_, ?_, ?_⟩
  · intro l asked fresh depth
    rcases Finset.mem_union.mp asked with literal | generated
    · exact Finset.mem_union_left _ (labels l literal (fun old => fresh (Finset.mem_union_left _ old)) depth)
    · obtain ⟨i, _, listed⟩ := Finset.mem_biUnion.mp generated
      have prior := (part i j ((joins i).symm ▸ joined)).1 l listed
        (fun old => fresh (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, old⟩))) depth
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, prior⟩)
  · intro u used fresh owned later
    rcases List.mem_append.mp used with literal | generated
    · exact (uses u literal (fun old => fresh (List.mem_append_left _ old)) owned later).imp id
        (Finset.mem_union_left _)
    · obtain ⟨i, _, used⟩ := List.mem_flatMap.mp generated
      have prior := (part i j ((joins i).symm ▸ joined)).2.1 u used
        (fun old => fresh (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, old⟩)))
        owned later
      exact prior.imp id (fun old => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, old⟩))
  · intro t asked fresh depth
    rcases List.mem_append.mp asked with literal | generated
    · exact Finset.mem_union_left _ (transitions t literal (fun old => fresh (List.mem_append_left _ old)) depth)
    · obtain ⟨i, _, asked⟩ := List.mem_flatMap.mp generated
      have prior := (part i j ((joins i).symm ▸ joined)).2.2 t asked
        (fun old => fresh (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, old⟩))) depth
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, prior⟩)

end Hilbert16.PacketCalculus
