import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.SlotExponents
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.Tools.RetainedFactorCosts
import Hilbert16.FlagSequences.ExponentTransport
/-! # Monomial products after raising a stored formula -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {m M : ℕ}

namespace Factors

/-- Zero extension is additive on the full exponent vector. -/
def extendAddHom (e : Fin m ↪o Fin M) : Space m →+ Space M where
  toFun := extendScaleCoefficient e
  map_zero' := by
    funext j
    by_cases hj : j ∈ range e
    · obtain ⟨i,rfl⟩ := hj
      rw [extendScaleCoefficient_old]
      rfl
    · exact extendScaleCoefficient_new _ _ _ hj
  map_add' a b := by
    funext j
    by_cases hj : j ∈ range e
    · obtain ⟨i,rfl⟩ := hj
      simp only [Pi.add_apply,extendScaleCoefficient_old]
    · simp [Pi.add_apply,extendScaleCoefficient_new _ _ _ hj]

end Factors

namespace PacketFormula

variable {d n k d' n' k' : ℕ}
    (f : PacketFormula d n m k) (s : Fin d → Fin d') (u : Fin n → Fin n')
    (v : Fin k → Fin k') (L : Space m →+ Space M)
    {a : ℕ → Option (Space m)} {b : ℕ → Option (Space M)}

theorem pureExponent_map_additive (same : ∀ i, b (s i).val = (a i.val).map L) :
    (f.map s u v L).pureExponent b = (f.pureExponent a).map L := by
  induction f with
  | base i => exact same i
  | mul f g hf hg =>
    simp only [map,pureExponent,hf,hg]
    cases f.pureExponent a <;> cases g.pureExponent a <;> simp
  | _ => rfl

theorem expose_map_additive (same : ∀ i, b (s i).val = (a i.val).map L) :
    (f.map s u v L).expose b = (f.expose a).map s u v L := by
  induction f with
  | base i =>
    simp only [map,expose,same]
    cases a i.val <;> rfl
  | add _ _ h j | mul _ _ h j => simp only [map,expose,h,j]
  | deriv _ _ h | freeDeriv _ _ h => simp only [map,expose,h]
  | analytic _ _ _ _ h => simp only [map,expose,h]
  | _ => rfl

theorem map_product_additive {z : ProductTerm d' n' M k'}
    (mem : z ∈ (f.map s u v L).products) :
    ∃ t ∈ f.products, z.1 = L t.1 := by
  induction f generalizing z with
  | add f g hf hg =>
    rcases List.mem_append.mp mem with left | right
    · obtain ⟨t,ht,eq⟩ := hf left
      exact ⟨t,List.mem_append_left _ ht,eq⟩
    · obtain ⟨t,ht,eq⟩ := hg right
      exact ⟨t,List.mem_append_right _ ht,eq⟩
  | mul f g hf hg =>
    obtain ⟨a,ha,join⟩ := List.mem_flatMap.mp mem
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp join
    obtain ⟨a',ha',ea⟩ := hf ha
    obtain ⟨b',hb',eb⟩ := hg hb
    refine ⟨joinTerm a' b',List.mem_flatMap.mpr ⟨a',ha',List.mem_map.mpr ⟨b',hb',rfl⟩⟩,?_⟩
    simp only [joinTerm,ea,eb,map_add]
  | monomial x =>
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨_,List.mem_singleton_self _,rfl⟩
  | _ =>
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨_,List.mem_singleton_self _,(map_zero L).symm⟩

theorem map_inner_additive {γ : Space M} (h : γ ∈ (f.map s u v L).innerExponents) :
    ∃ μ ∈ f.innerExponents, γ = L μ := by
  induction f with
  | add f g hf hg | mul f g hf hg =>
    rcases List.mem_append.mp h with left | right
    · obtain ⟨μ,hm,eq⟩ := hf left
      exact ⟨μ,List.mem_append_left _ hm,eq⟩
    · obtain ⟨μ,hm,eq⟩ := hg right
      exact ⟨μ,List.mem_append_right _ hm,eq⟩
  | deriv i f hf | freeDeriv i f hf =>
    rcases List.mem_append.mp h with outer | inner
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp outer
      obtain ⟨t,ht,eq⟩ := f.map_product_additive s u v L hz
      exact ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨t,ht,rfl⟩),eq⟩
    · obtain ⟨μ,hm,eq⟩ := hf inner
      exact ⟨μ,List.mem_append_right _ hm,eq⟩
  | analytic l G U fs hf =>
    obtain ⟨list,hl,inside⟩ := List.mem_flatten.mp h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    have entry (μ : Space m)
        (mem : μ ∈ (fs i).products.map Prod.fst ++ (fs i).innerExponents) :
        μ ∈ (PacketFormula.analytic l G U fs).innerExponents :=
      List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,mem⟩
    rcases List.mem_append.mp inside with outer | inner
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp outer
      obtain ⟨t,ht,eq⟩ := (fs i).map_product_additive s u v L hz
      exact ⟨_,entry _ (List.mem_append_left _ (List.mem_map.mpr ⟨t,ht,rfl⟩)),eq⟩
    · obtain ⟨μ,hm,eq⟩ := hf i inner
      exact ⟨μ,entry _ (List.mem_append_right _ hm),eq⟩
  | _ => cases h

/-- Every inverted exponent in a raised formula comes from one of
the original exposed exponents. -/
theorem exposed_map_additive_exponents {ps qs : List Instruction}
    (same : ∀ i, Factors.named M qs (s i).val = (Factors.named m ps i.val).map L)
    {γ : Space M} (mem : γ ∈ ((f.map s u v L).exposed qs).exponents) :
    ∃ μ ∈ (f.exposed ps).exponents, γ = L μ := by
  rw [exposed,expose_map_additive f s u v L same] at mem
  rcases List.mem_append.mp mem with outer | inner
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp outer
    obtain ⟨t,ht,eq⟩ := (f.exposed ps).map_product_additive s u v L hz
    exact ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨t,ht,rfl⟩),eq⟩
  · obtain ⟨μ,hm,eq⟩ := (f.exposed ps).map_inner_additive s u v L inner
    exact ⟨μ,List.mem_append_right _ hm,eq⟩

end PacketFormula

#print axioms Factors.extendAddHom
#print axioms PacketFormula.pureExponent_map_additive
#print axioms PacketFormula.exposed_map_additive_exponents

end Hilbert16.CleanRoom
