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
import Hilbert16.ExponentialMonomial.Pending.PrefixTruncationSourceContainment
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Requested growth labels of actual deep background children -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- Actual deep zero-prefix children are already in the source request.
The selected transition's exact_terms and truncation_terms put a in the
sourcePrefixTruncation at its deep budget. Insert its mapped transition into
displayedSourceTransitions, then the existing backgroundTransitionUses flatMap.
That fringe domain use witnesses RequestedBackgroundLabel at the actual next
index/prefix. No analogous nonzero-prefix coverage is asserted.
Source: 04-calculus.tex:141–158,299–308,315–346. -/
theorem displayedDeepBackgroundChild_fringe {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (l : Fin m)
    {a : ℝ}
    (ha : a ∈ (displayedBackgroundDeepTransition C γ scaleCoeff scaleRep h_src A E B
      t ht l).truncation.terms) :
    (⟨t.sign, PacketLabel.child t.band 0 a, some l, t.band, .fringe⟩ : PacketDomainUse m) ∈
      (displayedSourceRequest F C γ scaleCoeff scaleRep R).domainUses := by
  let M := max 0 t.budget + displayedTransitionDepth C γ t
  let deep : TransitionRequest m := { t with budget := M }
  have hdeep : deep ∈ displayedSourceTransitions C γ R := by
    unfold displayedSourceTransitions
    exact List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  let U := displayedBackgroundDeepTransition C γ scaleCoeff scaleRep h_src A E B t ht l
  have haSource : a ∈ (sourcePrefixTruncation (C.backgroundAtlas l).tree t.sign t.band
      0 M).terms := by
    apply ((sourcePrefixTruncation (C.backgroundAtlas l).tree t.sign t.band 0 M).exact_terms a).mpr
    constructor
    · exact (U.truncation.exact_terms a).mp ha |>.1
    · change a < max 0 M + 1
      exact U.truncation_terms a ha
  let u : PacketDomainUse m :=
    ⟨t.sign, PacketLabel.child t.band 0 a, some l, t.band, PacketRegion.fringe⟩
  apply mem_sourceUses_of_base F C γ scaleCoeff scaleRep R
  change u ∈ displayedBaseUses F C γ scaleCoeff R
  unfold displayedBaseUses
  refine List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨deep, hdeep, ?_⟩))
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, List.mem_finRange l,
    List.mem_map.mpr ⟨a, Finset.mem_toList.mpr haSource, rfl⟩⟩)

/-- The selected incoming fringe witnesses the requested growth label of
its nonterminal background child. -/
theorem displayedDeepBackgroundChild_requested {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (l : Fin m)
    (hnext : t.band.val + 1 < m) {a : ℝ}
    (ha : a ∈ (displayedBackgroundDeepTransition C γ scaleCoeff scaleRep h_src A E B
      t ht l).truncation.terms) :
    RequestedBackgroundLabel (displayedSourceRequest F C γ scaleCoeff scaleRep R)
      t.sign ⟨t.band.val + 1, hnext⟩ (Fin.snoc (0 : Space t.band.val) a) l :=
  ⟨_, displayedDeepBackgroundChild_fringe C γ scaleCoeff scaleRep h_src A E B t ht l ha,
    rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

end Hilbert16.ExponentialMonomial
