import Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes
import Hilbert16.OwningSymbols.Pending.BandTerminalOrigins
import Hilbert16.OwningSymbols.Pending.BandUseOrigins
import Hilbert16.OwningSymbols.Pending.ChildRequestHeld
/-! # Held preparation laws of the coefficient tails of a band

Source: 03-separation.tex:132–147 and 04-calculus.tex:141–158,280–304.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint
open private childDemand childReq_isPrefix from Hilbert16.OwningSymbols.Pending.BandTailCore
open private heldDemandsKept_atJoin
  from Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p i : Fin m}
  {ρ : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}

/-- Preparation laws for finite requests supplying main occurrences to the
arithmetic and band constructors. Earlier joins of a child do not select
that child's own coefficients. -/
structure PacketTailCore.HeldRequestLaws (T : PacketTailCore C D p ρ g) : Prop where
  covered : ∀ {L R} (hL : PrefixTailRequest p ρ L) (hR : PrefixTailRequest p ρ R),
    (∀ u ∈ R.domainUses, u.backgroundNode = none) → WordsItemsKept L R →
    (∀ j ∈ L.retainedJoins, p ≤ j → HeldMainEntryPrefixesAt j L R) →
    HeldItemsCovered (T.demand L hL) (T.demand R hR)
  entries : ∀ {L R} (hL : PrefixTailRequest p ρ L) (hR : PrefixTailRequest p ρ R),
    (∀ u ∈ R.domainUses, u.backgroundNode = none) → WordsItemsKept L R →
    HeldItemsCovered (T.demand L hL) (T.demand R hR) →
    ∀ j ∈ L.retainedJoins, HeldMainEntryPrefixesAt j L R → OwnedEntryPrefixesAt j L R →
      OwnedEntryPrefixesAt j (T.demand L hL) (T.demand R hR)
  labels : ∀ R (hR : PrefixTailRequest p ρ R), LabelsAtOrAfter p (T.demand R hR)
  terminal : ∀ R (hR : PrefixTailRequest p ρ R), TerminalLabelsFrom R (T.demand R hR)
  earlierUses : ∀ R (hR : PrefixTailRequest p ρ R), EarlierUsesFrom p R (T.demand R hR)

variable {hi : i.val + 1 < m} {π : Space i.val} {BD : BandData C D i hi π g}

private theorem OwnedEntryPrefixesAt.sameEarlier {j : Fin m} {L L' R : PacketRequest m n k b}
    (shape : L.SameGrowthShape L') (h : OwnedEntryPrefixesAt j L R) :
    OwnedEntryPrefixesAt j L' R := by
  obtain ⟨labels, uses, transitions, _⟩ := shape
  unfold OwnedEntryPrefixesAt at h ⊢
  simpa only [labels, uses, transitions] using h

/-- To read entering items at one join, it suffices to retain that join
while proving coverage. The preparation keeps the same finite item shape. -/
theorem PacketTailCore.HeldRequestLaws.entriesAt {T : PacketTailCore C D p ρ g}
    (laws : T.HeldRequestLaws) {L R : PacketRequest m n k b}
    (hL : PrefixTailRequest p ρ L) (hR : PrefixTailRequest p ρ R)
    (onlyMain : ∀ u ∈ R.domainUses, u.backgroundNode = none) (kept : WordsItemsKept L R)
    {j : Fin m} (joined : j ∈ L.retainedJoins) (main : HeldMainEntryPrefixesAt j L R)
    (input : OwnedEntryPrefixesAt j L R) :
    OwnedEntryPrefixesAt j (T.demand L hL) (T.demand R hR) := by
  let left := { L with retainedJoins := {j} }
  have leftPrefix : PrefixTailRequest p ρ left := hL
  have single : j ∈ left.retainedJoins := Finset.mem_singleton_self j
  have leftKept : WordsItemsKept left R := heldDemandsKept_atJoin kept joined
  have covered := laws.covered leftPrefix hR onlyMain leftKept (fun k member _ => by
    have eq : k = j := Finset.mem_singleton.mp member
    subst k
    exact main)
  have entry := laws.entries leftPrefix hR onlyMain leftKept covered j single main input
  exact OwnedEntryPrefixesAt.sameEarlier
    (T.demand_sameShape left L leftPrefix hL ⟨rfl, rfl, rfl, rfl⟩) entry

end Hilbert16.OwningSymbols
