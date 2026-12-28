import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedFactorTransitionData
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalFactorBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Source uses of every actual deep background and factor child -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Actual zero-prefix deep children retain their original source-domain use,
including when the child is terminal. -/
theorem displayedDeepBackgroundChild_sourceUse
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (l : Fin m) {a : ℝ}
    (ha : a ∈ (displayedBackgroundDeepTransition C γ scaleCoeff scaleRep h_src A E B t ht l).truncation.terms) :
    PacketDomainUse.mk t.sign (PacketLabel.child t.band 0 a) (some l) t.band .fringe ∈
      displayedSourceUses F C γ scaleCoeff R := by
  let M := max 0 t.budget + displayedTransitionDepth C γ t
  let deep : TransitionRequest m := { t with budget := M }
  let P := displayedBackgroundDeepTransition C γ scaleCoeff scaleRep h_src A E B t ht l
  have hdeep : deep ∈ displayedSourceTransitions C γ R :=
    List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  have haSource : a ∈ (sourcePrefixTruncation (C.backgroundAtlas l).tree t.sign t.band 0 M).terms :=
    ((sourcePrefixTruncation (C.backgroundAtlas l).tree t.sign t.band 0 M).exact_terms a).mpr
      ⟨((P.truncation.exact_terms a).mp ha).1, P.truncation_terms a ha⟩
  apply mem_sourceUses_of_base F C γ scaleCoeff scaleRep R
  unfold displayedBaseUses backgroundTransitionUses
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨deep, hdeep, ?_⟩))
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, List.mem_finRange l, ?_⟩)
  exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr haSource, rfl⟩

/-- Every deep factor child retains a source-domain use at its actual prefix,
including zero prefixes and terminal children. -/
theorem displayedDeepFactorChild_sourceUse
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (f : Fin m × Space t.band.val)
    (hf : f ∈ termFactors (displayedTerms C γ t.sign t.band t.prefixValues)) {a : ℝ}
    (ha : a ∈ (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht).kids f.1 f.2) :
    PacketDomainUse.mk t.sign (PacketLabel.child t.band f.2 a) (some f.1) t.band .fringe ∈
      displayedSourceUses F C γ scaleCoeff R := by
  by_cases hα : f.2 ≠ 0
  · let M := max 0 t.budget + displayedTransitionDepth C γ t
    let deep : TransitionRequest m := { t with budget := M }
    let P := displayedDeepFactorAt C γ scaleCoeff scaleRep h_src A E B t ht f.1 f.2 hα hf
    have hdeep : deep ∈ displayedSourceTransitions C γ R :=
      List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
    have haP : a ∈ P.truncation.terms := by
      dsimp [deepChildren] at ha
      rw [dite_eq_left hα, dite_eq_left hf] at ha
      exact ha
    have haSource : a ∈ (sourcePrefixTruncation (C.backgroundAtlas f.1).tree t.sign t.band f.2 M).terms :=
      ((sourcePrefixTruncation (C.backgroundAtlas f.1).tree t.sign t.band f.2 M).exact_terms a).mpr
        ⟨((P.truncation.exact_terms a).mp haP).1, P.truncation_terms a haP⟩
    apply mem_sourceUses_of_base F C γ scaleCoeff scaleRep R
    unfold displayedBaseUses backgroundTransitionUses
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨deep, hdeep, ?_⟩))
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, Finset.mem_toList.mpr hf, ?_⟩)
    exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr haSource, rfl⟩
  · have h0 : f.2 = 0 := not_not.mp hα
    dsimp [deepChildren] at ha
    rw [dite_eq_right hα] at ha
    rw [h0]
    exact displayedDeepBackgroundChild_sourceUse C γ scaleCoeff scaleRep h_src A E B t ht f.1 ha

#print axioms displayedDeepBackgroundChild_sourceUse
#print axioms displayedDeepFactorChild_sourceUse

end Hilbert16.ExponentialMonomial
