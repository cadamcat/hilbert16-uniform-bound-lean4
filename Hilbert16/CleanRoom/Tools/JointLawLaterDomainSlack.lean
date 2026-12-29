import Mathlib.Analysis.Normed.Module.Convex
import Hilbert16.Blueprint.Pending.NewLabelDomains
import Hilbert16.Blueprint.FlagCalculus.SourcePlanKeepsHeld
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeSupportedSource
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.FlagCalculus.HeldPreparationLists
import Hilbert16.FramePolynomial.RequestBoundsRestriction
import Hilbert16.OwningSymbols.Pending.BandTailHeldWithZeros
import Hilbert16.OwningSymbols.Pending.PreparedPrefixAtOrBeyond
import Hilbert16.OwningSymbols.Pending.PreparedNextHeld
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.OwningSymbols.TailDemandWords
/-! # Ordinary slack for the finite domains of a later request -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Metric

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Tag F n b) (R Q : PacketRequest m n k b)

private def laterDomains : Set (Set (ComplexSpace n)) :=
  { U | (∃ (sign : Bool) (α : PacketLabel m) (terminal : α.1 = Fin.last m),
        PacketRequest.NewLabel C R Q sign α ∧ U = (C.coefficient sign (α.terminalExponent terminal)).domain) ∨
      (U ∈ Q.ordinaryDomainRequirements ∧ U ∉ R.ordinaryDomainRequirements) ∨ PacketRequest.NewItemDomain C R Q U }

private theorem laterDomains_finite : (laterDomains C R Q).Finite := by
  let domains := ItemDomainLists.empty (m := m) (n := n) (b := b)
  let transition := Q.transitions.flatMap (domains.baseTransition C)
  let labels := Q.labels.toList.flatMap (domains.baseLabel C)
  let uses := Q.domainUses.flatMap (domains.baseUse C)
  let covered := transition ++ labels ++ uses ++ Q.ordinaryDomainRequirements
  apply covered.finite_toSet.subset
  intro U new
  have fromLabel (x : Bool × PacketLabel m) (member : x ∈ Q.labels) (inside : U ∈ domains.baseLabel C x) :
      U ∈ labels := List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr member, inside⟩
  have fromUse (u : PacketDomainUse m) (member : u ∈ Q.domainUses) (inside : U ∈ domains.baseUse C u) :
      U ∈ uses := List.mem_flatMap.mpr ⟨u, member, inside⟩
  have fromTransition (t : TransitionRequest m) (member : t ∈ Q.transitions) (inside : U ∈ domains.baseTransition C t) :
      U ∈ transition := List.mem_flatMap.mpr ⟨t, member, inside⟩
  change U ∈ covered
  simp only [covered, List.mem_append]
  rcases new with ⟨sign, α, terminal, new, rfl⟩ | ⟨listed, _⟩ | new
  · rcases PacketRequest.newLabel_domain_mem C terminal new with
      ⟨x, included, _, present⟩ | ⟨u, included, _, present⟩ | ⟨t, included, _, present⟩
    · exact Or.inl (Or.inl (Or.inr (fromLabel x included (List.mem_append_left _ (List.mem_append_left _ present)))))
    · exact Or.inl (Or.inr (fromUse u included (List.mem_append_left _ (List.mem_append_left _ present))))
    · exact Or.inl (Or.inl (Or.inl (fromTransition t included (List.mem_append_left _ (List.mem_append_left _ present)))))
  · exact Or.inr listed
  · rcases new with ⟨t, included, _, present⟩ | ⟨x, included, _, present⟩ | ⟨u, included, _, present⟩
    · exact Or.inl (Or.inl (Or.inl (fromTransition t included (List.mem_append_left _ (List.mem_append_right _ present)))))
    · exact Or.inl (Or.inl (Or.inr (fromLabel x included (List.mem_append_left _ (List.mem_append_right _ present)))))
    · exact Or.inl (Or.inr (fromUse u included (List.mem_append_left _ (List.mem_append_right _ present))))

end Hilbert16.Blueprint
