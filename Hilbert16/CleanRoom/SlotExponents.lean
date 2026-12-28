import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.StoredFactors
/-! # The exposed exponents after adjoining auxiliary slots

The old slot numbers and their monomial names are unchanged.
Consequently the arithmetic products expose the same exponents
both at the outer level and inside every analytic argument or jet.
Source: `05-elimination.tex:264–281,283–293,451–462`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {d n m k d' : ℕ} (f : PacketFormula d n m k)
    (τ : Fin d → Fin d')

theorem map_expose {a b : ℕ → Option (Space m)} (same : ∀ i, b (τ i).val = a i.val) :
    (f.map τ id id id).expose b = (f.expose a).map τ id id id := by
  induction f with
  | base i =>
    simp only [map, expose, same]
    cases a i.val <;> rfl
  | add _ _ h g | mul _ _ h g => simp only [map, expose, h, g]
  | deriv _ _ h | freeDeriv _ _ h => simp only [map, expose, h]
  | analytic _ _ _ _ h => simp only [map, expose, h]
  | _ => rfl

theorem map_product {u : ProductTerm d' n m k}
    (mem : u ∈ (f.map τ id id id).products) :
    ∃ z ∈ f.products, z.1 = u.1 := by
  induction f generalizing u with
  | add f g h j =>
    rcases List.mem_append.mp mem with left | right
    · obtain ⟨z, hz, eq⟩ := h left
      exact ⟨z, List.mem_append_left _ hz, eq⟩
    · obtain ⟨z, hz, eq⟩ := j right
      exact ⟨z, List.mem_append_right _ hz, eq⟩
  | mul f g h j =>
    obtain ⟨v, hv, x⟩ := List.mem_flatMap.mp mem
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp x
    obtain ⟨v', old, left⟩ := h hv
    obtain ⟨w', past, right⟩ := j hw
    exact ⟨joinTerm v' w', List.mem_flatMap.mpr ⟨v', old, List.mem_map.mpr ⟨w', past, rfl⟩⟩,
      congrArg₂ (· + ·) left right⟩
  | _ =>
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨_, List.mem_singleton_self _, rfl⟩

theorem map_inner {γ : Space m} (mem : γ ∈ (f.map τ id id id).innerExponents) :
    γ ∈ f.innerExponents := by
  induction f with
  | add _ _ h j | mul _ _ h j =>
    exact List.mem_append.mpr ((List.mem_append.mp mem).imp h j)
  | deriv _ f h | freeDeriv _ f h =>
    rcases List.mem_append.mp mem with outer | inner
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp outer
      exact List.mem_append_left _ (List.mem_map.mpr (f.map_product τ hv))
    exact List.mem_append_right _ (h inner)
  | analytic s G U fs h =>
    obtain ⟨l, hl, inside⟩ := List.mem_flatten.mp mem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    refine List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
    rcases List.mem_append.mp inside with outer | inner
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp outer
      exact List.mem_append_left _ (List.mem_map.mpr ((fs i).map_product τ hv))
    exact List.mem_append_right _ (h i inner)
  | _ => cases mem

theorem exposed_map_exponents {ps qs : List Instruction}
    (same : ∀ i, Factors.named m qs (τ i).val = Factors.named m ps i.val)
    {γ : Space m} (mem : γ ∈ ((f.map τ id id id).exposed qs).exponents) :
    γ ∈ (f.exposed ps).exponents := by
  rw [exposed, map_expose f τ same] at mem
  rcases List.mem_append.mp mem with outer | inner
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp outer
    exact List.mem_append_left _ (List.mem_map.mpr ((f.exposed ps).map_product τ hv))
  exact List.mem_append_right _ ((f.exposed ps).map_inner τ inner)

#print axioms map_expose
#print axioms exposed_map_exponents

end Hilbert16.CleanRoom.PacketFormula
