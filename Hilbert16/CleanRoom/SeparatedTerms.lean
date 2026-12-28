import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ArithmeticAtoms
import Hilbert16.CleanRoom.Collected
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.Retest.PrefixSupport
/-! # Products with at most one literal exponential

When one side of a product has no literal exponential, each
exponent of the other side is retained and the sides need no
joint correction. Derivatives and arguments of analytic calls
are collected at their own level.
Source: `05-elimination.tex:264–281,283–293,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k d : ℕ} {f g : PacketFormula d n m k} {γ : Space m}

theorem factorCount_le_expose (f : PacketFormula d n m k) (known : ℕ → Option (Space m)) :
    f.factorCount ≤ (f.expose known).factorCount := by
  induction f with
  | base => exact Nat.zero_le _
  | add f g hf hg | mul f g hf hg => exact Nat.add_le_add hf hg
  | _ => exact le_rfl

theorem product_zero (none : f.factorCount = 0) : ∀ a ∈ f.products, a.1 = 0 := by
  induction f with
  | monomial => cases none
  | add f g hf hg =>
    obtain ⟨left, right⟩ := Nat.add_eq_zero_iff.mp none
    intro a ha
    exact Or.elim (List.mem_append.mp ha) (hf left a) (hg right a)
  | mul f g hf hg =>
    obtain ⟨left, right⟩ := Nat.add_eq_zero_iff.mp none
    intro a ha
    obtain ⟨u, hu, rest⟩ := List.mem_flatMap.mp ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp rest
    exact (congrArg₂ (· + ·) (hf left u hu) (hg right v hv)).trans (zero_add _)
  | _ => intro a ha; rw [List.mem_singleton.mp ha]

theorem separated_of_small (small : f.factorCount + g.factorCount ≤ 1) :
    LiftRequest.separated f g := by
  intro a ha b hb _
  by_cases zero : f.factorCount = 0
  · exact Or.inl (product_zero zero a ha)
  · exact Or.inr (product_zero (by omega : g.factorCount = 0) b hb)

theorem mem_exponents_add :
    γ ∈ (f.add g).exponents ↔ γ ∈ f.exponents ∨ γ ∈ g.exponents := by
  simp only [exponents, products, innerExponents, List.map_append, List.mem_append]
  tauto

theorem mem_products_small (small : f.factorCount + g.factorCount ≤ 1) (nz : γ ≠ 0) :
    γ ∈ (f.mul g).products.map Prod.fst ↔
      γ ∈ f.products.map Prod.fst ∨ γ ∈ g.products.map Prod.fst := by
  rw [products]
  constructor
  · intro mem
    obtain ⟨_, term, rfl⟩ := List.mem_map.mp mem
    obtain ⟨u, hu, rest⟩ := List.mem_flatMap.mp term
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp rest
    by_cases zero : f.factorCount = 0
    · exact .inr (List.mem_map.mpr ⟨v, hv, by simp [joinTerm, product_zero zero u hu]⟩)
    · have h := product_zero (by omega : g.factorCount = 0) v hv
      exact .inl (List.mem_map.mpr ⟨u, hu, by simp [joinTerm, h]⟩)
  · rintro (mem | mem)
    · obtain ⟨u, hu, eq⟩ := List.mem_map.mp mem
      have used : f.factorCount ≠ 0 := fun h => nz (eq.symm.trans (product_zero h u hu))
      obtain ⟨v, hv⟩ := g.products_exist
      have h := product_zero (by omega : g.factorCount = 0) v hv
      exact List.mem_map.mpr ⟨joinTerm u v, List.mem_flatMap.mpr
        ⟨u, hu, List.mem_map.mpr ⟨v, hv, rfl⟩⟩, by simp [joinTerm, eq, h]⟩
    · obtain ⟨v, hv, eq⟩ := List.mem_map.mp mem
      have used : g.factorCount ≠ 0 := fun h => nz (eq.symm.trans (product_zero h v hv))
      obtain ⟨u, hu⟩ := f.products_exist
      have h := product_zero (by omega : f.factorCount = 0) u hu
      exact List.mem_map.mpr ⟨joinTerm u v, List.mem_flatMap.mpr
        ⟨u, hu, List.mem_map.mpr ⟨v, hv, rfl⟩⟩, by simp [joinTerm, eq, h]⟩

theorem mem_exponents_small (small : f.factorCount + g.factorCount ≤ 1) (nz : γ ≠ 0) :
    γ ∈ (f.mul g).exponents ↔ γ ∈ f.exponents ∨ γ ∈ g.exponents := by
  simp only [exponents, innerExponents, List.mem_append, mem_products_small small nz]
  tauto

#print axioms factorCount_le_expose
#print axioms product_zero
#print axioms separated_of_small
#print axioms mem_exponents_small

end Hilbert16.CleanRoom.PacketFormula
