import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ArithmeticAtoms
import Hilbert16.CleanRoom.Collected
import Hilbert16.CleanRoom.CollectedPlan
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.ProductExponents
import Hilbert16.CleanRoom.SeparatedTerms
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.Retest.PrefixSupport
/-! # Replaying the exact distribution of a product

For each term use one monomial of its net exponent. Its other
factors have no outer monomials. Each of their own arguments is
handled on its own list, with its own denominators.
Source: `05-elimination.tex:264–281,283–317,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k d : ℕ} {known : ℕ → Option (Space m)}

def insidePlan (known : ℕ → Option (Space m)) (z : PacketFormula d n m k) : Prop :=
  z.factorCount = 0 ∧ ∃ S, Plan known z S ∧ within S z.innerExponents

theorem plan_body (xs : List (PacketFormula d n m k)) (ready : ∀ z ∈ xs, insidePlan known z) :
    let f := xs.foldr PacketFormula.mul (.const 1)
    f.factorCount = 0 ∧ ∃ S, Plan known f S ∧ within S (xs.flatMap innerExponents) := by
  induction xs with
  | nil => exact ⟨rfl, ∅, .const 1, within.zero⟩
  | cons z zs ih =>
    obtain ⟨zero, S, plan, cover⟩ := ready z List.mem_cons_self
    obtain ⟨rest, T, other, inside⟩ := ih (fun y hy => ready y (List.mem_cons_of_mem _ hy))
    have small : z.factorCount + (zs.foldr PacketFormula.mul (.const 1)).factorCount ≤ 1 := by
      rw [zero, rest]
      omega
    exact ⟨by simp only [List.foldr_cons, factorCount, zero, rest, Nat.zero_add],
      S ∪ T, .mul (separated_of_small small) plan other, cover.append inside⟩

theorem plan_term (t : ProductTerm d n m k) (ready : ∀ z ∈ t.2, insidePlan known z) :
    ∃ S, Plan known (productFormula t) S ∧ within S (productExponents t) := by
  obtain ⟨zero, S, plan, cover⟩ := plan_body _ ready
  have one : within {t.1} [t.1] := by simp [within]
  refine ⟨{t.1} ∪ S, .mul (separated_of_small ?_) (.monomial _) plan, one.append cover⟩
  rw [zero]
  exact le_rfl

theorem plan_terms (xs : List (ProductTerm d n m k))
    (ready : ∀ t ∈ xs, ∀ z ∈ t.2, insidePlan known z) :
    ∃ S, Plan known ((xs.map productFormula).foldr PacketFormula.add (.const 0)) S ∧
      within S (xs.flatMap productExponents) := by
  induction xs with
  | nil => exact ⟨∅, .const 0, within.zero⟩
  | cons t ts ih =>
    obtain ⟨S, plan, cover⟩ := plan_term t (ready t List.mem_cons_self)
    obtain ⟨T, other, inside⟩ := ih (fun y hy => ready y (List.mem_cons_of_mem _ hy))
    exact ⟨S ∪ T, .add plan other, cover.append inside⟩

theorem arranged.distributed {f g : PacketFormula d n m k}
    (many : 2 ≤ ((f.mul g).expose known).factorCount)
    (ready : ∀ z ∈ ((f.mul g).expose known).factorsInOrder, insidePlan known z) :
    arranged known (f.mul g) := by
  let h := (f.mul g).expose known
  obtain ⟨S, plan, cover⟩ := plan_terms h.products
    (fun t ht z hz => ready z ((h.mem_product_body z).mpr ⟨t, ht, hz⟩))
  exact ⟨S, .distribute many plan,
    ⟨fun γ hγ => (h.exponents_iff γ).mpr (cover.1 γ hγ),
     fun γ seen => cover.2 γ ((h.exponents_iff γ).mp seen)⟩,
    fun _ _ => Or.inl (by omega)⟩

#print axioms plan_body
#print axioms plan_term
#print axioms plan_terms
#print axioms arranged.distributed

end Hilbert16.CleanRoom.PacketFormula
