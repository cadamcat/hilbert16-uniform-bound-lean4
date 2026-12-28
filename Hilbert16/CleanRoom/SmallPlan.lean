import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ArithmeticAtoms
import Hilbert16.CleanRoom.Collected
import Hilbert16.CleanRoom.CollectedPlan
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.SeparatedTerms
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.Retest.PrefixSupport
/-! # The factors of a product needing no distribution

A side with no literal monomial contributes zero exponential
order to each outer term. The inner exponents of either side
remain at their own analytic or derivative boundary.
Source: `05-elimination.tex:264–281,283–293,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k d : ℕ} {f g : PacketFormula d n m k}
  {known : ℕ → Option (Space m)} {γ : Space m}

theorem left_of_small (small : f.factorCount + g.factorCount ≤ 1) (seen : γ ∈ f.exponents)
    (active : f.factorCount ≠ 0 ∨ γ ∈ f.innerExponents) :
    γ ∈ (f.mul g).exponents ∧
    ((f.mul g).factorCount ≠ 0 ∨ γ ∈ (f.mul g).innerExponents) := by
  by_cases inner : γ ∈ f.innerExponents
  · have mem : γ ∈ (f.mul g).innerExponents := List.mem_append_left _ inner
    exact ⟨List.mem_append_right _ mem, .inr mem⟩
  have pos := active.resolve_right inner
  obtain ⟨u, hu, eq⟩ := List.mem_map.mp ((List.mem_append.mp seen).resolve_right inner)
  obtain ⟨v, hv⟩ := g.products_exist
  have h := product_zero (by omega : g.factorCount = 0) v hv
  refine ⟨List.mem_append_left _ (List.mem_map.mpr ⟨joinTerm u v, ?_, ?_⟩), .inl ?_⟩
  · exact List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨v, hv, rfl⟩⟩
  · simp [joinTerm, eq, h]
  · rw [factorCount]
    omega

theorem right_of_small (small : f.factorCount + g.factorCount ≤ 1) (seen : γ ∈ g.exponents)
    (active : g.factorCount ≠ 0 ∨ γ ∈ g.innerExponents) :
    γ ∈ (f.mul g).exponents ∧
    ((f.mul g).factorCount ≠ 0 ∨ γ ∈ (f.mul g).innerExponents) := by
  by_cases inner : γ ∈ g.innerExponents
  · have mem : γ ∈ (f.mul g).innerExponents := List.mem_append_right _ inner
    exact ⟨List.mem_append_right _ mem, .inr mem⟩
  have pos := active.resolve_right inner
  obtain ⟨v, hv, eq⟩ := List.mem_map.mp ((List.mem_append.mp seen).resolve_right inner)
  obtain ⟨u, hu⟩ := f.products_exist
  have h := product_zero (by omega : f.factorCount = 0) u hu
  refine ⟨List.mem_append_left _ (List.mem_map.mpr ⟨joinTerm u v, ?_, ?_⟩), .inl ?_⟩
  · exact List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨v, hv, rfl⟩⟩
  · simp [joinTerm, eq, h]
  · rw [factorCount]
    omega

theorem arranged.small_product (left : arranged known f) (right : arranged known g)
    (small : (f.expose known).factorCount + (g.expose known).factorCount ≤ 1) :
    arranged known (.mul f g) := by
  obtain ⟨S, hf, lf, af⟩ := left
  obtain ⟨T, hg, rg, ag⟩ := right
  have sep := separated_of_small
    ((Nat.add_le_add (f.factorCount_le_expose known) (g.factorCount_le_expose known)).trans small)
  have both (γ : Space m) (mem : γ ∈ S ∪ T) :
      γ ∈ ((f.mul g).expose known).exponents ∧
      (((f.mul g).expose known).factorCount ≠ 0 ∨ γ ∈ ((f.mul g).expose known).innerExponents) :=
    Or.elim mem (fun l => left_of_small small (lf.1 γ l) (af γ l))
      (fun r => right_of_small small (rg.1 γ r) (ag γ r))
  refine ⟨S ∪ T, .mul sep hf hg, ⟨fun γ h => (both γ h).1, ?_⟩, fun γ h => (both γ h).2⟩
  intro γ mem neg
  have nz : γ ≠ 0 := by
    rintro rfl
    rw [exponentOfCoordinates_zero] at neg
    exact lt_irrefl _ neg
  exact Or.imp (fun a => lf.2 _ a neg) (fun a => rg.2 _ a neg)
    ((mem_exponents_small small nz).mp mem)

#print axioms arranged.small_product

end Hilbert16.CleanRoom.PacketFormula
