import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SumAtlasDef
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.Tails
import Hilbert16.OwningSymbols.WordsItemsKept
/-! # Held demands of sums and products

The requested part and the prepared factor parts use the same held joins.
The coefficient cuts change the ordinary room of their union.
Source: 03-separation.tex:91–112,132–147; 04-calculus.tex:245–313.
-/

set_option autoImplicit false

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem unionReq_heldDemandsKept {L₁ L₂ R₁ R₂ : PacketRequest m n k b}
    (same : L₁.retainedJoins = L₂.retainedJoins)
    (left : WordsItemsKept L₁ R₁) (right : WordsItemsKept L₂ R₂) :
    WordsItemsKept (unionReq L₁ L₂) (unionReq R₁ R₂) := by
  classical
  have joined : (unionReq L₁ L₂).retainedJoins = L₁.retainedJoins := by
    change L₁.retainedJoins ∪ L₂.retainedJoins = L₁.retainedJoins
    rw [← same, Finset.union_self]
  have atLeft {j} (hj : j ∈ (unionReq L₁ L₂).retainedJoins) : j ∈ L₁.retainedJoins :=
    joined ▸ hj
  have atRight {j} (hj : j ∈ (unionReq L₁ L₂).retainedJoins) : j ∈ L₂.retainedJoins :=
    same ▸ atLeft hj
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro nonempty
    exact Finset.union_subset
      (fun _ hw => Finset.mem_union_left _ (left.1 (joined ▸ nonempty) hw))
      (fun _ hw => Finset.mem_union_right _ (right.1 ((joined.trans same) ▸ nonempty) hw))
  · intro j hj l mem touches
    rcases Finset.mem_union.mp mem with old | new
    · exact Finset.mem_union_left _ (left.2.labels j (atLeft hj) l old touches)
    · exact Finset.mem_union_right _ (right.2.labels j (atRight hj) l new touches)
  · intro j hj u mem touches
    rcases List.mem_append.mp mem with old | new
    · exact List.mem_append_left _ (left.2.uses j (atLeft hj) u old touches)
    · exact List.mem_append_right _ (right.2.uses j (atRight hj) u new touches)
  · intro j hj r mem
    rcases Finset.mem_union.mp mem with old | new
    · exact (left.2.normalizations j (atLeft hj) r old).imp (Finset.mem_union_left _) id
    · exact (right.2.normalizations j (atRight hj) r new).imp (Finset.mem_union_right _) id
  · intro j hj t mem touches fresh
    rcases List.mem_append.mp mem with old | new
    · exact Finset.mem_union_left _ (left.2.transitions j (atLeft hj) t old touches
        (fun h => fresh (List.mem_append_left _ h)))
    · exact Finset.mem_union_right _ (right.2.transitions j (atRight hj) t new touches
        (fun h => fresh (List.mem_append_right _ h)))
  · intro j hj t mem earlier
    rcases List.mem_append.mp mem with old | new
    · exact List.mem_append_left _ (left.2.earlierTransitions j (atLeft hj) t old earlier)
    · exact List.mem_append_right _ (right.2.earlierTransitions j (atRight hj) t new earlier)

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}

/-- Preparation of a sum keeps the held demands when both summand preparations
keep them for the mapped request. -/
theorem sumLeafDemand_heldDemandsKept
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h)
    {L R : PacketRequest m n k b} (hL : PrefixTailRequest p π L)
    (hR : PrefixTailRequest p π R) (kept : WordsItemsKept L R)
    (first : WordsItemsKept (firstSummandDemand T₁ T₂ L hL) (firstSummandDemand T₁ T₂ R hR))
    (second : WordsItemsKept (secondSummandDemand T₁ T₂ L hL) (secondSummandDemand T₁ T₂ R hR)) :
    WordsItemsKept (sumLeafDemand T₁ T₂ L hL) (sumLeafDemand T₁ T₂ R hR) := by
  have j₁ : (firstSummandDemand T₁ T₂ L hL).retainedJoins = L.retainedJoins :=
    (T₁.demand_loose _ _).retainedJoins
  have j₂ : (secondSummandDemand T₁ T₂ L hL).retainedJoins = L.retainedJoins :=
    (T₂.demand_loose _ _).retainedJoins
  have together :
      (unionReq (tailRequested p π L) (firstSummandDemand T₁ T₂ L hL)).retainedJoins =
        (secondSummandDemand T₁ T₂ L hL).retainedJoins := by
    change L.retainedJoins ∪ (firstSummandDemand T₁ T₂ L hL).retainedJoins = _
    rw [j₁, j₂, Finset.union_self]
  obtain ⟨words, ⟨labels, uses, normalizations, transitions, earlier⟩⟩ :=
    unionReq_heldDemandsKept together
      (unionReq_heldDemandsKept j₁.symm (tailRequested_heldDemandsKept p π kept) first) second
  exact ⟨words, labels, uses, normalizations, transitions, earlier⟩

/-- Preparation of a product keeps the held demands when both factor preparations
keep them for the mapped requests. -/
theorem productLeafDemand_heldDemandsKept
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π' h)
    (hN₁ : NormalAtlas p π T₁.atlas) (hN₂ : NormalAtlas p π' T₂.atlas)
    {L R : PacketRequest m n k b} (hL : PrefixTailRequest p (π + π') L)
    (hR : PrefixTailRequest p (π + π') R) (kept : WordsItemsKept L R)
    (left : WordsItemsKept (leftDemand T₁ T₂ hN₁ hN₂ L hL) (leftDemand T₁ T₂ hN₁ hN₂ R hR))
    (right : WordsItemsKept (rightDemand T₁ T₂ hN₁ hN₂ L hL) (rightDemand T₁ T₂ hN₁ hN₂ R hR)) :
    WordsItemsKept (productLeafDemand T₁ T₂ hN₁ hN₂ L hL)
      (productLeafDemand T₁ T₂ hN₁ hN₂ R hR) := by
  have j₁ : (leftDemand T₁ T₂ hN₁ hN₂ L hL).retainedJoins = L.retainedJoins :=
    (T₁.demand_loose _ _).retainedJoins
  have j₂ : (rightDemand T₁ T₂ hN₁ hN₂ L hL).retainedJoins = L.retainedJoins :=
    (T₂.demand_loose _ _).retainedJoins
  have together :
      (unionReq (tailRequested p (π + π') L) (leftDemand T₁ T₂ hN₁ hN₂ L hL)).retainedJoins =
        (rightDemand T₁ T₂ hN₁ hN₂ L hL).retainedJoins := by
    change L.retainedJoins ∪ (leftDemand T₁ T₂ hN₁ hN₂ L hL).retainedJoins = _
    rw [j₁, j₂, Finset.union_self]
  obtain ⟨words, ⟨labels, uses, normalizations, transitions, earlier⟩⟩ :=
    unionReq_heldDemandsKept together
      (unionReq_heldDemandsKept j₁.symm (tailRequested_heldDemandsKept p (π + π') kept) left) right
  exact ⟨words, labels, uses, normalizations, transitions, earlier⟩

#print axioms sumLeafDemand_heldDemandsKept
#print axioms productLeafDemand_heldDemandsKept

end Hilbert16.OwningSymbols
