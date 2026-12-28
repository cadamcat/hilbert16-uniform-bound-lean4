import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # The actual deepened displayed transition belongs to the base request -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- Refinement retains the actual deepened source transition.
Insert t in the mapped half of displayedSourceTransitions, then use the
transition component of h_src. Keep all transition data except its budget.
Source: 04-calculus.tex:291–308,315–346. -/
theorem displayedDeepTransition_mem_source {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) :
    { t with budget := max 0 t.budget + displayedTransitionDepth C γ t } ∈ Q.transitions := by
  have hmem : { t with budget := max 0 t.budget + displayedTransitionDepth C γ t } ∈
      (displayedSourceRequest F C γ scaleCoeff scaleRep R).transitions := by
    apply List.mem_append_left
    show { t with budget := max 0 t.budget + displayedTransitionDepth C γ t } ∈
      displayedSourceTransitions C γ R
    unfold displayedSourceTransitions
    exact List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  exact h_src.2.2.2.2.2.2.1 _ hmem


section FactorOccurrences

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Tag F n b) (γ : Space m)
  (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
  (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
  {R Q : PacketRequest m n k b}
  (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
  (t : TransitionRequest m) (ht : t ∈ R.transitions)

include ht in
/-- Each factor of this parent and every zero-prefix background already
has a use on the parent's band. Only its transition budget needs to be
specified separately. Source: 03-separation.tex:115–147 and
04-calculus.tex:101–109,141–158,291–306,315–346. -/
theorem displayedDeepFactor_use (l : Fin m) (α : Space t.band.val)
    (needed : α = 0 ∨ (l, α) ∈ termFactors (displayedTerms C γ t.sign t.band t.prefixValues)) :
    PacketDomainUse.mk t.sign ⟨t.band.castSucc, α⟩ (some l) t.band .band ∈
      (displayedSourceRequest F C γ scaleCoeff scaleRep R).domainUses := by
  have hp := parent_mem_outputLabels F C γ scaleCoeff R ht
  apply taylorFactorUses_subset_of_label F C γ scaleCoeff scaleRep R hp
  unfold taylorFactorUses
  simp only [Prod.fst, Prod.snd]
  rw [dite_eq_left (show t.band.castSucc.val < m from t.band.isLt)]
  rcases needed with rfl | hf
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩)
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨(l, α), Finset.mem_toList.mpr
      (mem_termFactors_labelTerms hf), rfl⟩)

include ht h_src in
/-- The selected use witnesses the background transition request at
the factor's own prefix. Source: 03-separation.tex:132–147 and
04-calculus.tex:141–158,291–306,315–346. -/
theorem displayedDeepFactor_requestedAt (l : Fin m) (α : Space t.band.val)
    (needed : α = 0 ∨ (l, α) ∈ termFactors (displayedTerms C γ t.sign t.band t.prefixValues)) :
    RequestedBackgroundTransition Q l t.sign t.band α
      ⟨t.sign, t.band, α, max 0 t.budget + displayedTransitionDepth C γ t⟩ :=
  ⟨⟨rfl, rfl⟩, _, h_src.2.2.2.1 _
    (displayedDeepFactor_use C γ scaleCoeff scaleRep t ht l α needed),
    rfl, rfl, rfl, rfl, Or.inl rfl⟩

include ht h_src in
/-- Each prefix needed by a Taylor factor has its own transition at the
chosen depth in the base request. No second expansion is requested.
Source: 03-separation.tex:132–147 and 04-calculus.tex:291–306,315–346. -/
theorem displayedDeepFactor_mem (α : Space t.band.val)
    (needed : α = 0 ∨ ∃ l, (l, α) ∈ termFactors (displayedTerms C γ t.sign t.band t.prefixValues)) :
    (⟨t.sign, t.band, α, max 0 t.budget + displayedTransitionDepth C γ t⟩ :
      TransitionRequest m) ∈ Q.transitions := by
  refine h_src.2.2.2.2.2.2.1 _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨t, ht, ?_⟩))
  unfold displayedFactorTransitions
  rcases needed with rfl | ⟨l, hf⟩
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(l, α), Finset.mem_toList.mpr hf, rfl⟩)

end FactorOccurrences

end Hilbert16.ExponentialMonomial
