import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CollectedPlan
import Hilbert16.CleanRoom.FactorSets
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.Retest.PrefixSupport
/-! # The exponents of a multiplier and of its width

Only the outer arithmetic contributes to a sum with the
width exponent. An inner term of a jet or analytic argument
has its original exponent. A negative outer sum has a
negative summand in the multiplier.
Source: `05-elimination.tex:264–281,283–317,451–462`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Set LiftRequest
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k d : ℕ} {u : PacketFormula d n m k} {γ β δ : Space m} {S : Set (Space m)}

def outerTerms (u : PacketFormula d n m k) := u.products.map Prod.fst

theorem width_exponents :
    β ∈ (u.mul (.monomial γ)).exponents ↔
      (∃ δ ∈ u.outerTerms, δ + γ = β) ∨ β ∈ u.innerExponents := by
  simp only [exponents, List.mem_append, List.mem_map, products, innerExponents,
    List.append_nil, List.mem_flatMap, List.mem_singleton, outerTerms]
  constructor
  · rintro (⟨t, ⟨v, hv, w, hw, rfl⟩, rfl⟩ | inner)
    · subst w
      exact .inl ⟨v.1, ⟨v, hv, rfl⟩, rfl⟩
    · exact .inr inner
  · rintro (⟨δ, ⟨v, hv, rfl⟩, rfl⟩ | inner)
    · exact .inl ⟨_, ⟨v, hv, (γ, []), rfl, rfl⟩, rfl⟩
    · exact .inr inner

open Classical in
def widthMarks (u : PacketFormula d n m k) (γ δ : Space m) : Set (Space m) :=
  if δ ∈ u.outerTerms ∧ exponentOfCoordinates m (δ + γ) < 0 then {δ, δ + γ} else {δ}

theorem width_negative (strict : 0 < exponentOfCoordinates m γ)
    (neg : exponentOfCoordinates m (δ + γ) < 0) : exponentOfCoordinates m δ < 0 := by
  rw [exponent_sum] at neg
  exact lt_trans (lt_add_of_pos_right _ strict) neg

theorem width_cover (strict : 0 < exponentOfCoordinates m γ)
    (cover : within S u.exponents)
    (mem : β ∈ (u.mul (.monomial γ)).exponents)
    (neg : exponentOfCoordinates m β < 0) :
    β ∈ factorSets (u.widthMarks γ) S := by
  classical
  rcases width_exponents.mp mem with ⟨δ, seen, rfl⟩ | inner
  · refine ⟨δ, cover.2 δ (List.mem_append_left _ seen) (width_negative strict neg), ?_⟩
    rw [widthMarks, if_pos ⟨seen, neg⟩]
    exact .inr rfl
  · refine ⟨β, cover.2 β (List.mem_append_right _ inner) neg, ?_⟩
    unfold widthMarks
    split <;> simp

theorem widthMarks_whole (strict : 0 < exponentOfCoordinates m γ)
    (positive : 0 ≤ exponentOfCoordinates m δ) : u.widthMarks γ δ = {δ} :=
  if_neg (fun h => positive.not_gt (width_negative strict h.2))

theorem width_lifted (hu : δ ∈ u.outerTerms) :
    δ + γ ∈ (u.mul (.monomial γ)).exponents :=
  width_exponents.mpr (Or.inl ⟨δ, hu, rfl⟩)

#print axioms width_exponents
#print axioms width_negative
#print axioms width_cover
#print axioms widthMarks_whole
#print axioms width_lifted

end Hilbert16.CleanRoom.PacketFormula
