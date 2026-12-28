import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundReachable
import Hilbert16.OwningSymbols.Pending.ArithmeticOwnedEntryPrefixes
import Hilbert16.OwningSymbols.Pending.BandHeldRead
import Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes
import Hilbert16.OwningSymbols.Pending.BandTailHeldEntries
import Hilbert16.OwningSymbols.Pending.BandTerminalOrigins
import Hilbert16.OwningSymbols.Pending.BandUseOrigins
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
import Hilbert16.OwningSymbols.WordsItemsKept
/-! # Held preparation laws of the background leaves

Source: 03-separation.tex:91–112,132–147 and 04-calculus.tex:141–158,280–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.IndependentDerivatives
open private heldDemandsKept_atJoin
  from Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {π : Space p.val}

/-- An earlier background read retains the owner and region of an input read.
The listed and transition parents begin at the tail's own band. -/
theorem backgroundDemand_earlierUsesFrom (node : Fin m)
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R) :
    EarlierUsesFrom p R (backgroundDemand node p π R) := by
  classical
  intro u used earlier
  rw [mem_backgroundDemand_uses] at used
  rcases used with original | added
  · exact ⟨u, original, rfl, rfl⟩
  · simp only [backgroundGeneratedUses, List.mem_append] at added
    rcases added with (listed | copied) | parent
    · obtain ⟨x, selected, huse⟩ := List.mem_filterMap.mp listed
      have depth := tailRequested_labelsAtOrAfter hR x (Finset.mem_toList.mp selected)
      unfold labelBackgroundUse at huse
      split at huse
      · cases huse
        exact (not_lt_of_ge depth earlier).elim
      · contradiction
    · obtain ⟨v, paid, rfl⟩ := List.mem_map.mp copied
      exact ⟨v, (List.mem_filter.mp paid).1, rfl, rfl⟩
    · obtain ⟨t, paid, rfl⟩ := List.mem_map.mp parent
      exact (not_lt_of_ge (hR.2 t paid).1 earlier).elim

theorem backgroundReachableTailCoreOf_heldRequestLaws (node : Fin m) :
    (backgroundReachableTailCoreOf C D node p π).HeldRequestLaws := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L R _ _ _ kept _
    obtain ⟨labels, uses, norms, transitions, earlier⟩ :=
      (backgroundDemand_heldDemandsKept node p π kept).2
    exact ⟨labels, uses, norms, transitions, earlier⟩
  · intro L R _ _ _ kept _ j joined _ entry
    let before := { L with retainedJoins := {j} }
    have single : j ∈ before.retainedJoins := Finset.mem_singleton_self j
    have seed : HeldOwnedEntryPrefixes before R := by
      intro k picked
      have eq : k = j := Finset.mem_singleton.mp picked
      subst k
      exact entry
    have covers : HeldItemsCovered before R := (heldDemandsKept_atJoin kept joined).2
    exact backgroundDemand_keepsOwnedEntryPrefixes node p π covers seed j single
  · intro R hR
    exact tailRequested_labelsAtOrAfter hR
  · intro R _
    exact tailRequested_terminalLabelsFrom p π R
  · intro R hR
    exact backgroundDemand_earlierUsesFrom node hR

#print axioms backgroundReachableTailCoreOf_heldRequestLaws

end Hilbert16.OwningSymbols
