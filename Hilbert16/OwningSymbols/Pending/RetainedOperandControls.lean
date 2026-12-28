import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.ProductDefs
/-! # Main occurrences and words of derivative operand requests

Source: 04-calculus.tex:101–127,245–268,280–304,356–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b)
  (p q : Fin m) (π : Space p.val) {L R : PacketRequest m n k b}

/-- The selected tail operand keeps the input main uses and evaluates each
additional coefficient on its actual owning fringe. -/
theorem derivTailRequest_onlyMainUses (slot : ComplexDerivativeSlot (n + k))
    (main : ∀ u ∈ R.domainUses, u.backgroundNode = none) :
    ∀ u ∈ (derivTailRequest V S p π slot R).domainUses, u.backgroundNode = none := by
  intro u used
  simp only [derivTailRequest, List.mem_append] at used
  rcases used with ((original | fiber) | fromTransition) | derivativeChildren
  · exact main u original
  · obtain ⟨v, _, mapped⟩ := List.mem_flatMap.mp fiber
    cases background : v.backgroundNode with
    | none =>
      simp only [background, List.mem_map] at mapped
      obtain ⟨_, _, rfl⟩ := mapped
      rfl
    | some node =>
      simp only [background] at mapped
      exact (List.not_mem_nil mapped).elim
  · obtain ⟨t, _, member⟩ := List.mem_flatMap.mp fromTransition
    obtain ⟨s, _, child⟩ := List.mem_flatMap.mp member
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp child
    rfl
  · obtain ⟨t, _, child⟩ := List.mem_flatMap.mp derivativeChildren
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp child
    rfl

/-- Symbol operands read main occurrences of their finite fibers and
children on their actual transition fringes. -/
theorem derivSymbolRequest_onlyMainUses :
    ∀ u ∈ (derivSymbolRequest V S p π q R).domainUses, u.backgroundNode = none := by
  intro u used
  rcases List.mem_append.mp used with fiber | fromTransition
  · obtain ⟨v, _, mapped⟩ := List.mem_flatMap.mp fiber
    cases background : v.backgroundNode with
    | none =>
      simp only [background, List.mem_map] at mapped
      obtain ⟨_, _, rfl⟩ := mapped
      rfl
    | some node =>
      simp only [background] at mapped
      exact (List.not_mem_nil mapped).elim
  · obtain ⟨t, _, member⟩ := List.mem_flatMap.mp fromTransition
    obtain ⟨s, _, child⟩ := List.mem_flatMap.mp member
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp child
    rfl

/-- Extending each selected word by the same slot preserves the held word
restriction. -/
theorem derivTailRequest_wordsKept (slot : ComplexDerivativeSlot (n + k)) (kept : WordsKept L R) :
    WordsKept (derivTailRequest V S p π slot L) (derivTailRequest V S p π slot R) := by
  classical
  intro joined w used
  have sub := kept joined
  rcases Finset.mem_union.mp used with original | extended
  · exact Finset.mem_union_left _ (sub original)
  · obtain ⟨v, original, rfl⟩ := Finset.mem_image.mp extended
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (sub original))

#print axioms derivTailRequest_onlyMainUses
#print axioms derivSymbolRequest_onlyMainUses
#print axioms derivTailRequest_wordsKept

end Hilbert16.OwningSymbols
