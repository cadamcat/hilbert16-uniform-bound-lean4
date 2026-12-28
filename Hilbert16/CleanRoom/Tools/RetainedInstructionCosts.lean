import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.Tools.RestrictionStageInduction
import Hilbert16.CleanRoom.Tools.RetainedFactorCosts
import Hilbert16.CleanRoom.Tools.RetainedFormulaCosts
import Hilbert16.FlagSequences.ExponentTransport
/-! # The named exponents at paired instructions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E D : Endpoint source}

namespace PacketFormula

theorem map_identity_RetainedInstructionCosts {d n m k : ℕ} (f : PacketFormula d n m k) :
    f.map id id id id = f := by
  induction f <;> simp_all [map]

end PacketFormula

namespace Retention

variable (g : Retention E D)

/-- The old and new named monomials agree by zero extension after
each pair of matched stores. Other matched instructions leave the
names unchanged. -/
theorem named_after_matched_step (count : E.d = D.d) {i j : Instruction} (step : g.step i j)
    (ps qs : List Instruction)
    (same : ∀ l, Factors.named D.m qs l =
      (Factors.named E.m ps l).map (extendScaleCoefficient g.node)) :
    ∀ l, Factors.named D.m (qs ++ [j]) l =
      (Factors.named E.m (ps ++ [i]) l).map (extendScaleCoefficient g.node) := by
  intro l
  rcases step with ⟨f,rfl,rfl⟩ | ⟨_,_,_,_,rfl,rfl,_⟩ | ⟨_,_,rfl,rfl⟩ |
    ⟨_,_,_,_,rfl,rfl,_⟩ | ⟨_,_,_,_,_,_,_,_,_,rfl,rfl,_⟩ |
    ⟨_,_,_,_,rfl,rfl,_,_⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals try (simpa only [Factors.named_append,List.foldl_cons,List.foldl_nil,Factors.remember] using same l)
  simp only [Factors.named_append,List.foldl_cons,List.foldl_nil,Factors.remember,dif_pos rfl,
    Fin.cast_refl,Function.comp_id,PacketFormula.map_identity_RetainedInstructionCosts]
  have pure := f.pureExponent_map_additive g.slot g.ordinary g.free (Factors.extendAddHom g.node)
    (fun i => by
      have eq : (g.slot i).val = i.val := by rw [g.slot_eq_cast count]; rfl
      rw [eq]
      exact same _)
  have read : (g.raise f).pureExponent (Factors.named D.m qs) =
      (f.pureExponent (Factors.named E.m ps)).map (extendScaleCoefficient g.node) := pure
  have newMap : (g.raise f).map id id id (fun γ => γ) = g.raise f := PacketFormula.map_identity_RetainedInstructionCosts _
  have oldMap : f.map id id id (fun γ => γ) = f := PacketFormula.map_identity_RetainedInstructionCosts _
  rw [dif_pos True.intro,dif_pos True.intro,newMap,oldMap,read]
  have next : D.d+1=E.d+1 := congrArg (·+1) count.symm
  rw [next]
  by_cases eq : l = E.d+1
  · subst l
    simp
  · rw [Function.update_of_ne eq,Function.update_of_ne eq,same]

/-- Every charge of a matched instruction is the zero extension of
a charge belonging to the actual preceding old instruction list. -/
theorem charge_of_matched_step (count : E.d = D.d) {i j : Instruction} (step : g.step i j)
    (ps qs : List Instruction)
    (same : ∀ l, Factors.named D.m qs l =
      (Factors.named E.m ps l).map (extendScaleCoefficient g.node))
    {γ : Space D.m} (member : γ ∈ Factors.charge D.F qs j) :
    ∃ μ ∈ Factors.charge E.F ps i, γ = extendScaleCoefficient g.node μ := by
  rcases step with ⟨f,rfl,rfl⟩ | ⟨_,_,_,_,rfl,rfl,_⟩ | ⟨_,_,rfl,rfl⟩ |
    ⟨_,_,_,_,rfl,rfl,_⟩ | ⟨_,_,_,_,_,_,_,_,_,rfl,rfl,_⟩ |
    ⟨_,_,_,_,rfl,rfl,_,_⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals try exact False.elim (List.not_mem_nil member)
  simp only [Factors.charge,dif_pos rfl,Fin.cast_refl,Function.comp_id] at member ⊢
  obtain ⟨ν,hν,hcost⟩ := List.mem_flatMap.mp member
  have raised := f.exposed_map_additive_exponents g.slot g.ordinary g.free
    (Factors.extendAddHom g.node) (ps := ps) (qs := qs) (fun i => by
      have eq : (g.slot i).val = i.val := by rw [g.slot_eq_cast count]; rfl
      rw [eq]
      exact same _) hν
  obtain ⟨μ,hμ,eq⟩ := raised
  rw [show ν = extendScaleCoefficient g.node μ from eq] at hcost
  obtain ⟨v,hv,read⟩ := g.retained_costs_mem μ hcost
  exact ⟨v,List.mem_flatMap.mpr ⟨μ,hμ,hv⟩,read⟩

end Retention

#print axioms Retention.named_after_matched_step
#print axioms Retention.charge_of_matched_step

end Hilbert16.CleanRoom
