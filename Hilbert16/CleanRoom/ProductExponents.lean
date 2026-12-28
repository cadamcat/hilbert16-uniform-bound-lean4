import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ArithmeticAtoms
import Hilbert16.CleanRoom.Collected
import Hilbert16.CleanRoom.CollectedPlan
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialProducts
/-! # The exponents in all collected terms

Every retained factor occurs in at least one product. Its
internal charges are still evaluated on their own argument
or derivative, independently of the outer exponent.
Source: `05-elimination.tex:264–281,283–293,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k d : ℕ}

def productExponents (t : ProductTerm d n m k) : List (Space m) :=
  t.1 :: t.2.flatMap innerExponents

theorem mem_product_body (f z : PacketFormula d n m k) :
    z ∈ f.factorsInOrder ↔ ∃ t ∈ f.products, z ∈ t.2 := by
  induction f with
  | add f g hf hg =>
    simp only [factorsInOrder, products, List.mem_append, hf, hg]
    grind
  | mul f g hf hg =>
    rw [factorsInOrder, products, List.mem_append, hf, hg]
    constructor
    · rintro (⟨a, ha, inside⟩ | ⟨b, hb, inside⟩)
      · obtain ⟨b, hb⟩ := g.products_exist
        exact ⟨joinTerm a b, List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩,
          List.mem_append_left _ inside⟩
      · obtain ⟨a, ha⟩ := f.products_exist
        exact ⟨joinTerm a b, List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩,
          List.mem_append_right _ inside⟩
    · rintro ⟨t, ht, inside⟩
      obtain ⟨a, ha, rest⟩ := List.mem_flatMap.mp ht
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp rest
      exact Or.imp (fun h => ⟨a, ha, h⟩) (fun h => ⟨b, hb, h⟩) (List.mem_append.mp inside)
  | _ => simp [factorsInOrder, products]

theorem factors_inner (f : PacketFormula d n m k) :
    f.factorsInOrder.flatMap innerExponents = f.innerExponents := by
  induction f with
  | add f g hf hg | mul f g hf hg =>
    simp only [factorsInOrder, innerExponents, List.flatMap_append, hf, hg]
  | _ => simp [factorsInOrder, innerExponents]

theorem exponents_iff (f : PacketFormula d n m k) (γ : Space m) :
    γ ∈ f.exponents ↔ γ ∈ f.products.flatMap productExponents := by
  rw [exponents, List.mem_append, List.mem_map, ← f.factors_inner, List.mem_flatMap, List.mem_flatMap]
  constructor
  · rintro (⟨t, ht, eq⟩ | ⟨z, hz, inner⟩)
    · exact ⟨t, ht, List.mem_cons.mpr (.inl eq.symm)⟩
    · obtain ⟨t, ht, hz⟩ := (f.mem_product_body z).mp hz
      exact ⟨t, ht, List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨z, hz, inner⟩))⟩
  · rintro ⟨t, ht, mem⟩
    rcases List.mem_cons.mp mem with eq | inner
    · exact .inl ⟨t, ht, eq.symm⟩
    · obtain ⟨z, hz, inside⟩ := List.mem_flatMap.mp inner
      exact .inr ⟨z, (f.mem_product_body z).mpr ⟨t, ht, hz⟩, inside⟩

theorem factor_count_zero {f z : PacketFormula d n m k} (mem : z ∈ f.factorsInOrder) :
    z.factorCount = 0 := by
  induction f with
  | add f g hf hg | mul f g hf hg => exact Or.elim (List.mem_append.mp mem) hf hg
  | monomial => cases mem
  | _ => rw [List.mem_singleton.mp mem]; rfl

#print axioms mem_product_body
#print axioms exponents_iff
#print axioms factor_count_zero

end Hilbert16.CleanRoom.PacketFormula
