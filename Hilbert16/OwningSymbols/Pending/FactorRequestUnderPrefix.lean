import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.Pending.FactorRequests
import Hilbert16.OwningSymbols.Pending.RequestUnderPrefix
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Prefixes of factor requests

Source: 04-calculus.tex:245–268,280–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open private reachable_coord prodFiber_reachable from Hilbert16.OwningSymbols.Pending.FactorRequests

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem factorLabel_underPrefix {i p : Fin m} {π π' : Space p.val}
    {V₁ V₂ : PacketAtlas Tag F n b}
    (V₁normal : NormalAtlas p π V₁) (V₂normal : NormalAtlas p π' V₂)
    (left : Bool) {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    {q : Space d.val × Space d.val} (hit : q ∈ prodFiber V₁ V₂ sign d μ)
    (parent : i ≤ p) (depth : i.val ≤ d.val) :
    UnderPrefix i (fun x => (if left then π else π') (Fin.castLE (Fin.le_iff_val_le_val.mp parent) x))
      ⟨d, if left then q.1 else q.2⟩ := by
  obtain ⟨h₁, h₂⟩ := prodFiber_reachable V₁ V₂ sign d μ hit
  refine ⟨depth, ?_⟩
  intro x
  have below := x.isLt.trans_le (Fin.le_iff_val_le_val.mp parent)
  cases left with
  | true => exact reachable_coord V₁normal h₁ below
  | false => exact reachable_coord V₂normal h₂ below

/-- The factors selected below a common shorter prefix keep that prefix.
The current child coordinate may split between the factors. -/
theorem factorRequest_underPrefix {i p : Fin m} {μ : Space i.val} {π π' : Space p.val}
    {V₁ V₂ : PacketAtlas Tag F n b}
    (V₁normal : NormalAtlas p π V₁) (V₂normal : NormalAtlas p π' V₂) (left : Bool)
    (parent : i ≤ p) (leftPrefix : ∀ x : Fin i.val, π (Fin.castLE (Fin.le_iff_val_le_val.mp parent) x) = μ x)
    (rightPrefix : ∀ x : Fin i.val, π' (Fin.castLE (Fin.le_iff_val_le_val.mp parent) x) = μ x)
    {R : PacketRequest m n k b} (h : RequestUnderPrefix i μ R) :
    RequestUnderPrefix i μ (factorRequest V₁ V₂ left R) := by
  classical
  have prefixEq : (fun x : Fin i.val =>
      (if left then π else π') (Fin.castLE (Fin.le_iff_val_le_val.mp parent) x)) = μ := by
    cases left
    · exact funext rightPrefix
    · exact funext leftPrefix
  have factor {sign : Bool} {d : Fin (m + 1)} {value : Space d.val}
      {q : Space d.val × Space d.val} (fiber : q ∈ prodFiber V₁ V₂ sign d value)
      (depth : i.val ≤ d.val) : UnderPrefix i μ ⟨d, if left then q.1 else q.2⟩ :=
    prefixEq ▸ factorLabel_underPrefix V₁normal V₂normal left fiber parent depth
  refine ⟨?_, ?_, ?_⟩
  · intro l asked
    simp only [factorRequest, factorListedLabels, Finset.mem_biUnion, Finset.mem_image] at asked
    obtain ⟨x, selected, q, hq, rfl⟩ := asked
    exact factor hq (h.labels x selected).choose
  · intro u used
    simp only [factorRequest, List.mem_append] at used
    rcases used with copied | cut
    · obtain ⟨v, paid, mapped⟩ := List.mem_flatMap.mp copied
      cases node : v.backgroundNode with
      | none =>
        simp only [node, List.mem_map] at mapped
        obtain ⟨q, hq, rfl⟩ := mapped
        exact factor (Finset.mem_toList.mp hq) (h.uses v paid).choose
      | some l =>
        simp only [node, List.mem_singleton] at mapped
        subst u
        exact h.uses v paid
    · simp only [factorTransitionUses, List.mem_append, List.mem_flatMap, List.mem_map] at cut
      rcases cut with ⟨t, ht, a, _, q, hq, rfl⟩ | ⟨t, ht, q, hq, item⟩
      · exact factor (Finset.mem_toList.mp hq)
          ((h.transitions t ht).choose.trans (Nat.le_succ _))
      · have preserve := factor (Finset.mem_toList.mp hq) (h.transitions t ht).choose
        rcases List.mem_cons.mp item with rfl | child
        · exact preserve
        · obtain ⟨a, _, rfl⟩ := List.mem_map.mp child
          exact underPrefix_child preserve a
  · intro t asked
    simp only [factorRequest, List.mem_flatMap, List.mem_map] at asked
    obtain ⟨origin, ht, q, hq, rfl⟩ := asked
    exact factor (Finset.mem_toList.mp hq) (h.transitions origin ht).choose

#print axioms factorRequest_underPrefix

end Hilbert16.OwningSymbols
