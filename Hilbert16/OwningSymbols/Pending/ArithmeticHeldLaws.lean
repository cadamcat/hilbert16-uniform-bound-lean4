import Hilbert16.OwningSymbols.Pending.SummandRequests
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.Pending.BandTailHeldEntries
import Hilbert16.OwningSymbols.Pending.FactorEntryPrefixNext
import Hilbert16.OwningSymbols.Pending.SummandMainEntries
import Hilbert16.OwningSymbols.Pending.ArithmeticHeldEntries
import Hilbert16.OwningSymbols.TailDemandWords
/-! # Held preparation laws of literal sums and products

Source: 03-separation.tex:91–112,132–147 and 04-calculus.tex:245–268,280–304.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.IndependentDerivatives
open private heldDemandsKept_atJoin tailRequested_keepsOwnedEntryPrefixesAt
  from Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}

private theorem subsetEntries {j : Fin m} {L R : PacketRequest m n k b}
    (input : OwnedEntryPrefixesAt j L R) :
    HeldOwnedEntryPrefixes { L with retainedJoins := {j} } R := by
  intro i joined
  have eq : i = j := Finset.mem_singleton.mp joined
  subst i
  exact input

private theorem factorRequest_keepsMainEntryPrefixesAt (V₁ V₂ : PacketAtlas Tag F n b) (side : Bool)
    {L R : PacketRequest m n k b} {j : Fin m} (join : j ∈ L.retainedJoins)
    (kept : WordsItemsKept L R) (announced : HeldMainEntryPrefixesAt j L R) :
    HeldMainEntryPrefixesAt j (factorRequest V₁ V₂ side L) (factorRequest V₁ V₂ side R) :=
  factorRequest_keepsHeldEntryPrefixes V₁ V₂ side (heldDemandsKept_atJoin kept join).2 announced

end Hilbert16.OwningSymbols
