import Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.OwningSymbols.SumAtlasDef
/-! # Held entering prefixes under arithmetic preparation

Source: 03-separation.tex:132–147 and 04-calculus.tex:245–268,280–304.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open private tailRequested_keepsOwnedEntryPrefixesAt
  from Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem unionReq_keepsOwnedEntryPrefixesAt {j : Fin m} {L₁ L₂ R₁ R₂ : PacketRequest m n k b}
    (oldLeft : OwnedEntryPrefixesAt j L₁ R₁) (oldRight : OwnedEntryPrefixesAt j L₂ R₂) :
    OwnedEntryPrefixesAt j (unionReq L₁ L₂) (unionReq R₁ R₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro l asked fresh depth
    rcases Finset.mem_union.mp asked with inLeft | inRight
    · exact Finset.mem_union_left _ (oldLeft.1 l inLeft
        (fun old => fresh (Finset.mem_union_left _ old)) depth)
    · exact Finset.mem_union_right _ (oldRight.1 l inRight
        (fun old => fresh (Finset.mem_union_right _ old)) depth)
  · intro u asked fresh owned owner
    rcases List.mem_append.mp asked with inLeft | inRight
    · exact (oldLeft.2.1 u inLeft (fun old => fresh (List.mem_append_left _ old)) owned owner).imp id
        (Finset.mem_union_left _)
    · exact (oldRight.2.1 u inRight (fun old => fresh (List.mem_append_right _ old)) owned owner).imp id
        (Finset.mem_union_right _)
  · intro t asked fresh depth
    rcases List.mem_append.mp asked with inLeft | inRight
    · exact Finset.mem_union_left _ (oldLeft.2.2 t inLeft
        (fun old => fresh (List.mem_append_left _ old)) depth)
    · exact Finset.mem_union_right _ (oldRight.2.2 t inRight
        (fun old => fresh (List.mem_append_right _ old)) depth)

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}

end Hilbert16.OwningSymbols
