import Hilbert16.OwningSymbols.Pending.BandTailHeldWithZeros
/-! # Held preparation on a finite request with reserved zeros

Source: 03-separation.tex:132–147 and 04-calculus.tex:141–158,280–304.
-/

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint
open private OwnedEntryPrefixesAt.monoEarlier from Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}

/-- A preparation already preserving its own held requests also preserves
them with the same core's zero items available. -/
theorem PacketTailCore.HeldRequestLaws.withFixedZeros {T : PacketTailCore C D p π g}
    (laws : T.HeldRequestLaws) : T.HeldWithZeros := by
  refine ⟨?_, ?_, ?_, laws.terminal, ?_⟩
  · intro L R hL hR onlyMain kept announced
    exact heldItemsCovered_refine_left (withZeros_refines C _) rfl
      (laws.covered hL hR onlyMain kept announced)
  · intro L R hL hR onlyMain kept _ j joined main input
    exact OwnedEntryPrefixesAt.monoEarlier (laws.entriesAt hL hR onlyMain kept joined main input)
      (withZeros_refines C _)
  · intro R hR l mem earlier
    exact (not_lt_of_ge (laws.labels R hR l mem) earlier).elim
  · intro R hR u mem earlier
    exact Or.inr (laws.earlierUses R hR u mem earlier)

end Hilbert16.OwningSymbols
