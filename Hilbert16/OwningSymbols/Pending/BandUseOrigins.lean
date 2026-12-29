import Batteries.Tactic.OpenPrivate
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.OwningSymbols.SumAtlasDef
/-! # Origins of uses before a tail band

A generated transition use belongs to its transition's owning band.
Source: 03-separation.tex:132–147 and 04-calculus.tex:291–304.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint
open private demandParts childDemand joinReqs_mem_uses
  from Hilbert16.OwningSymbols.Pending.BandTailCore

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p i : Fin m}
  {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}

/-- Uses before the selected tail band are read at the owner and
region of an input use. -/
def EarlierUsesFrom (p : Fin m) (R P : PacketRequest m n k b) : Prop :=
  ∀ u ∈ P.domainUses, u.owner < p →
    ∃ v ∈ R.domainUses, v.owner = u.owner ∧ v.region = u.region

/-- A summand uses the transition's children at its own fringe. -/
theorem summandRequest_earlierUsesFrom (V₁ V₂ : PacketAtlas Tag F n b)
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R) :
    EarlierUsesFrom p R (summandRequest V₁ V₂ R) := by
  intro u mem earlier
  rcases List.mem_append.mp mem with old | child
  · exact ⟨u, old, rfl, rfl⟩
  · obtain ⟨t, ht, child⟩ := List.mem_flatMap.mp child
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp child
    exact (not_lt_of_ge (hR.2 t ht).1 earlier).elim

/-- A product factor preserves the region of a mapped use. Its
transition parents and children are read at the transition's fringe. -/
theorem factorRequest_earlierUsesFrom (V₁ V₂ : PacketAtlas Tag F n b) (left : Bool)
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R) :
    EarlierUsesFrom p R (factorRequest V₁ V₂ left R) := by
  intro u mem earlier
  rcases List.mem_append.mp mem with requested | generated
  · obtain ⟨v, hv, mapped⟩ := List.mem_flatMap.mp requested
    cases node : v.backgroundNode with
    | none =>
      simp only [node] at mapped
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp mapped
      exact ⟨v, hv, rfl, rfl⟩
    | some l =>
      simp only [node, List.mem_singleton] at mapped
      subst u
      exact ⟨v, hv, rfl, rfl⟩
  · rcases List.mem_append.mp generated with outputCut | factorCut
    · obtain ⟨t, ht, outputCut⟩ := List.mem_flatMap.mp outputCut
      obtain ⟨_, _, fiber⟩ := List.mem_flatMap.mp outputCut
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp fiber
      exact (not_lt_of_ge (hR.2 t ht).1 earlier).elim
    · obtain ⟨t, ht, factorCut⟩ := List.mem_flatMap.mp factorCut
      obtain ⟨_, _, used⟩ := List.mem_flatMap.mp factorCut
      rcases List.mem_cons.mp used with rfl | child
      · exact (not_lt_of_ge (hR.2 t ht).1 earlier).elim
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp child
        exact (not_lt_of_ge (hR.2 t ht).1 earlier).elim

variable {hi : i.val + 1 < m} {ρ : Space i.val} {BD : BandData C D i hi ρ g}

end Hilbert16.OwningSymbols
