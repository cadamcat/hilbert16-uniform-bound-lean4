import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.Pending.ArithmeticDemandHeld
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SumAtlasDef
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.RawProductTree
/-! # Origins of uses before a tail band

A generated transition use belongs to its transition's owning band.
Source: 03-separation.tex:132–147 and 04-calculus.tex:291–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint
open private demandParts childDemand joinReqs_mem_uses
  from Hilbert16.OwningSymbols.Pending.BandTailCore

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p i : Fin m}
  {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}

/-- Uses before the selected tail band are read at the owner and
region of an input use. -/
def EarlierUsesFrom (p : Fin m) (R P : PacketRequest m n k b) : Prop :=
  ∀ u ∈ P.domainUses, u.owner < p →
    ∃ v ∈ R.domainUses, v.owner = u.owner ∧ v.region = u.region

theorem EarlierUsesFrom.trans {R P Q : PacketRequest m n k b}
    (first : EarlierUsesFrom p R P) (second : EarlierUsesFrom p P Q) :
    EarlierUsesFrom p R Q := by
  intro u mem earlier
  obtain ⟨v, paid, owner, region⟩ := second u mem earlier
  obtain ⟨w, original, owner', region'⟩ := first v paid (owner.symm ▸ earlier)
  exact ⟨w, original, owner'.trans owner, region'.trans region⟩

/-- A summand uses the transition's children at its own fringe. -/
theorem summandRequest_earlierUsesFrom (V₁ V₂ : PacketAtlas Tag F n b)
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R) :
    EarlierUsesFrom p R (summandRequest V₁ V₂ R) := by
  intro u mem earlier
  rcases List.mem_append.mp mem with old | child
  · exact ⟨u, old, rfl, rfl⟩
  · obtain ⟨t, ht, child⟩ := List.mem_flatMap.mp child
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp child
    exact (not_lt_of_ge (hR.2 t ht).1 earlier).elim

/-- A product factor preserves the region of a mapped use. Its
transition parents and children are read at the transition's fringe. -/
theorem factorRequest_earlierUsesFrom (V₁ V₂ : PacketAtlas Tag F n b) (left : Bool)
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R) :
    EarlierUsesFrom p R (factorRequest V₁ V₂ left R) := by
  intro u mem earlier
  rcases List.mem_append.mp mem with requested | generated
  · obtain ⟨v, hv, mapped⟩ := List.mem_flatMap.mp requested
    cases node : v.backgroundNode with
    | none =>
      simp only [node] at mapped
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp mapped
      exact ⟨v, hv, rfl, rfl⟩
    | some l =>
      simp only [node, List.mem_singleton] at mapped
      subst u
      exact ⟨v, hv, rfl, rfl⟩
  · rcases List.mem_append.mp generated with outputCut | factorCut
    · obtain ⟨t, ht, outputCut⟩ := List.mem_flatMap.mp outputCut
      obtain ⟨_, _, fiber⟩ := List.mem_flatMap.mp outputCut
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp fiber
      exact (not_lt_of_ge (hR.2 t ht).1 earlier).elim
    · obtain ⟨t, ht, factorCut⟩ := List.mem_flatMap.mp factorCut
      obtain ⟨_, _, used⟩ := List.mem_flatMap.mp factorCut
      rcases List.mem_cons.mp used with rfl | child
      · exact (not_lt_of_ge (hR.2 t ht).1 earlier).elim
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp child
        exact (not_lt_of_ge (hR.2 t ht).1 earlier).elim

private theorem earlierUsesFrom_unionReq {L P Q : PacketRequest m n k b}
    (left : EarlierUsesFrom p L P) (right : EarlierUsesFrom p L Q) :
    EarlierUsesFrom p L (unionReq P Q) := by
  intro u mem earlier
  exact (List.mem_append.mp mem).elim (fun h => left u h earlier) (fun h => right u h earlier)

/-- Uses in the sum of two preparations retain the owners and regions
of their input once they precede the selected band. -/
theorem sumLeafDemand_earlierUsesFrom
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h)
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R)
    (first : EarlierUsesFrom p (summandRequest T₁.atlas T₂.atlas R) (firstSummandDemand T₁ T₂ R hR))
    (second : EarlierUsesFrom p (summandRequest T₁.atlas T₂.atlas R) (secondSummandDemand T₁ T₂ R hR)) :
    EarlierUsesFrom p R (sumLeafDemand T₁ T₂ R hR) :=
  earlierUsesFrom_unionReq (earlierUsesFrom_unionReq (fun u mem _ => ⟨u, mem, rfl, rfl⟩)
    ((summandRequest_earlierUsesFrom _ _ hR).trans first))
    ((summandRequest_earlierUsesFrom _ _ hR).trans second)

/-- Uses in a product preparation retain the owners and regions of
their input once they precede the selected band. -/
theorem productLeafDemand_earlierUsesFrom
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π' h)
    (hN₁ : NormalAtlas p π T₁.atlas) (hN₂ : NormalAtlas p π' T₂.atlas)
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p (π + π') R)
    (left : EarlierUsesFrom p (factorRequest T₁.atlas T₂.atlas true R) (leftDemand T₁ T₂ hN₁ hN₂ R hR))
    (right : EarlierUsesFrom p (factorRequest T₁.atlas T₂.atlas false R) (rightDemand T₁ T₂ hN₁ hN₂ R hR)) :
    EarlierUsesFrom p R (productLeafDemand T₁ T₂ hN₁ hN₂ R hR) :=
  earlierUsesFrom_unionReq (earlierUsesFrom_unionReq (fun u mem _ => ⟨u, mem, rfl, rfl⟩)
    ((factorRequest_earlierUsesFrom _ _ true hR).trans left))
    ((factorRequest_earlierUsesFrom _ _ false hR).trans right)

variable {hi : i.val + 1 < m} {ρ : Space i.val} {BD : BandData C D i hi ρ g}

/-- Uses before the band have their owners and regions in the original
request, as long as each selected preparation has the same property. -/
theorem bandDemand_earlierUsesFrom (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i ρ R)
    (root : EarlierUsesFrom i R (RE.demand R hR))
    (children : ∀ a ∈ bandChildKeys i R,
      EarlierUsesFrom ⟨i.val + 1, hi⟩ (childReq i ρ a R) (childDemand BD a R)) :
    EarlierUsesFrom i R (bandDemand BA RE R hR) := by
  intro u mem earlier
  rcases (joinReqs_mem_uses _ _ _).mp mem with requested | ⟨P, part, inP⟩
  · exact ⟨u, requested, rfl, rfl⟩
  simp only [demandParts, List.mem_cons, List.mem_map] at part
  rcases part with rfl | ⟨a, active, rfl⟩
  · exact root u inP earlier
  · have beforeChild : u.owner < (⟨i.val + 1, hi⟩ : Fin m) :=
      lt_trans earlier (show i.val < i.val + 1 from Nat.lt_succ_self _)
    obtain ⟨v, selected, owner, region⟩ := children a active u inP beforeChild
    exact ⟨v, (List.mem_filter.mp selected).1, owner, region⟩

#print axioms summandRequest_earlierUsesFrom
#print axioms factorRequest_earlierUsesFrom
#print axioms sumLeafDemand_earlierUsesFrom
#print axioms productLeafDemand_earlierUsesFrom
#print axioms bandDemand_earlierUsesFrom

end Hilbert16.OwningSymbols
