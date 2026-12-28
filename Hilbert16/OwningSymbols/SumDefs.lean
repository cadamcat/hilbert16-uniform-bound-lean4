import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.RequestUnion
import Hilbert16.OwningSymbols.WordsItemsKept
import Hilbert16.PacketCalculus.ArithmeticCore
/-!
# Sums of tails: requests

A request to the sum of two tails under the same prefix is answered by both
summands at one summand request: the same labels and uses, every transition one
budget deeper (`max 0 M + 1`), and fringe uses for the children of the source
truncation of the sum tree at that depth. This cut contains every child a
summand transition can retain.
Source: 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The depth of the summand transitions for an output budget `M`. -/
def summandBudget (M : ℝ) : ℝ := max 0 M + 1

/-- The children of the source truncation of the sum tree at the summand depth. -/
def sumSourceChildren (V₁ V₂ : PacketAtlas Tag F n b) (t : TransitionRequest m) : Finset ℝ :=
  (sourcePrefixTruncation (addPacketTrees V₁.tree V₂.tree) t.sign t.band t.prefixValues
    (summandBudget t.budget)).terms

/-- Fringe uses of the summand children. -/
def summandChildUses (V₁ V₂ : PacketAtlas Tag F n b) (R : PacketRequest m n k b) :
    List (PacketDomainUse m) :=
  R.transitions.flatMap fun t =>
    (sumSourceChildren V₁ V₂ t).toList.map fun a =>
      ⟨t.sign, ⟨nextLevel t.band, Fin.snoc t.prefixValues a⟩, none, t.band, .fringe⟩

open Classical in
/-- The finite child indices for the ordinary room cut. -/
def summandChildLabels (V₁ V₂ : PacketAtlas Tag F n b) (R : PacketRequest m n k b) :
    Finset (Bool × PacketLabel m) :=
  (R.transitions.flatMap fun t =>
    (sumSourceChildren V₁ V₂ t).toList.map fun a =>
      (t.sign, (⟨nextLevel t.band, Fin.snoc t.prefixValues a⟩ : PacketLabel m))).toFinset

/-- The common summand request of a sum request. -/
def summandRequest (V₁ V₂ : PacketAtlas Tag F n b) (R : PacketRequest m n k b) :
    PacketRequest m n k b :=
  { R with
    domainUses := R.domainUses ++ summandChildUses V₁ V₂ R
    transitions := R.transitions.map fun t =>
      ⟨t.sign, t.band, t.prefixValues, summandBudget t.budget⟩ }

/-- At a selected join the summands use only demands already covered there.
A retained child is used on its parent's fringe. Source: 03-separation.tex:132–147;
04-calculus.tex:245–253,291–313. -/
theorem summandRequest_heldDemandsKept (V₁ V₂ : PacketAtlas Tag F n b)
    {R Q : PacketRequest m n k b} (kept : WordsItemsKept R Q) :
    WordsItemsKept (summandRequest V₁ V₂ R) (summandRequest V₁ V₂ Q) := by
  refine ⟨kept.1, kept.2.labels, ?_, kept.2.normalizations, ?_, ?_⟩
  · intro j hj u mem touches
    change u ∈ Q.domainUses ++ summandChildUses V₁ V₂ Q at mem
    show u ∈ R.domainUses ++ summandChildUses V₁ V₂ R
    rcases List.mem_append.mp mem with old | child
    · exact List.mem_append_left _ (kept.2.uses j hj u old touches)
    · simp only [summandChildUses, List.mem_flatMap] at child
      obtain ⟨t, ht, child⟩ := child
      have before : t.band ≤ j := by
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp child
        rcases touches with earlier | ⟨_, region⟩
        · exact earlier
        · cases region
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨t, kept.2.earlierTransitions j hj t ht before, child⟩)
  · intro j hj t mem touches fresh
    simp only [summandRequest, List.mem_map] at mem fresh
    obtain ⟨old, mem, rfl⟩ := mem
    exact kept.2.transitions j hj old mem touches (fun h => fresh ⟨old, h, rfl⟩)
  · intro j hj t mem before
    simp only [summandRequest, List.mem_map] at mem ⊢
    obtain ⟨old, mem, rfl⟩ := mem
    exact ⟨old, kept.2.earlierTransitions j hj old mem before, rfl⟩

#print axioms summandRequest_heldDemandsKept

/-- An evaluation of a sum atlas is the sum of the summand evaluations: on the
intersection of their domains, with added jets. -/
def SumEvalSpec {C : PacketCore Tag F n b} {V₁ V₂ V : PacketAtlas Tag F n b}
    {S₁ S₂ S : PacketRequest m n k b} {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {E : PacketEvaluation C T} (L₁ : TailEvalOn S₁ V₁ E) (L₂ : TailEvalOn S₂ V₂ E)
    (L : TailEvalOn S V E) : Prop :=
  (∀ sign α, L.domain sign α = L₁.domain sign α ∩ L₂.domain sign α) ∧
  ∀ sign α word z, z ∈ L.domain sign α →
    (L.raw sign α).jet word z = (L₁.raw sign α).jet word z + (L₂.raw sign α).jet word z

end Hilbert16.OwningSymbols
