import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.Pending.BackgroundTransitionUsesBackground
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.FormalRateTranslation
/-!
# The displayed source request keeps guarded uses

Source: 04-calculus.tex:315–354.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem transitionUses_guarded (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (t : TransitionRequest m) {u : PacketDomainUse m}
    (hu : u ∈ transitionUses F C γ scaleCoeff t) (hnone : u.backgroundNode = none) :
    u.owner.val = u.label.1.val ∨
      (u.owner.val + 1 = u.label.1.val ∧ u.region = .fringe) ∨ u.label.1.val = m := by
  unfold transitionUses at hu
  rcases List.mem_cons.mp hu with hu | hu
  · subst u
    left
    rfl
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    right
    left
    constructor
    · simp [PacketLabel.child]
    · rfl

private theorem displayedBaseUses_guarded (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    {R : PacketRequest m n k b} (hR : TailUsesGuarded R) {u : PacketDomainUse m}
    (hu : u ∈ displayedBaseUses F C γ scaleCoeff R) (hnone : u.backgroundNode = none) :
    u.owner.val = u.label.1.val ∨
      (u.owner.val + 1 = u.label.1.val ∧ u.region = .fringe) ∨ u.label.1.val = m := by
  change u ∈
    (((R.domainUses ++ R.transitions.flatMap (transitionUses F C γ scaleCoeff)) ++
      (displayedSourceTransitions C γ R).flatMap (backgroundTransitionUses C γ)) ++
        zeroPrefixUses m) at hu
  rcases List.mem_append.mp hu with hprefix | hzero
  · rcases List.mem_append.mp hprefix with hprefix | hbackground
    · rcases List.mem_append.mp hprefix with hrequest | htransition
      · exact hR u hrequest hnone
      · obtain ⟨t, ht, hu⟩ := List.mem_flatMap.mp htransition
        exact transitionUses_guarded F C γ scaleCoeff t hu hnone
    · obtain ⟨t, ht, hu⟩ := List.mem_flatMap.mp hbackground
      change u ∈ backgroundTransitionUses C γ t at hu
      exact False.elim ((backgroundTransitionUses_background C γ t hu) hnone)
  · change u ∈ zeroPrefixUses m at hzero
    unfold zeroPrefixUses at hzero
    obtain ⟨sign, hs, hu⟩ := List.mem_flatMap.mp hzero
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
    left
    rfl

private theorem displayedSourceUses_guarded (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    {R : PacketRequest m n k b} (hR : TailUsesGuarded R) {u : PacketDomainUse m}
    (hu : u ∈ displayedSourceUses F C γ scaleCoeff R) (hnone : u.backgroundNode = none) :
    u.owner.val = u.label.1.val ∨
      (u.owner.val + 1 = u.label.1.val ∧ u.region = .fringe) ∨ u.label.1.val = m := by
  unfold displayedSourceUses at hu
  rcases List.mem_append.mp hu with hmain | htaylor
  · unfold displayedMainUses at hmain
    rcases List.mem_append.mp hmain with hbase | hown
    · exact displayedBaseUses_guarded F C γ scaleCoeff hR hbase hnone
    · exact Or.inl (PacketRequest.mem_mainBandUses hown).2.2.2.1
  · rcases List.mem_append.mp htaylor with factors | fixed
    · rcases List.mem_append.mp factors with labels | occurrences
      · obtain ⟨x, _, factor⟩ := List.mem_flatMap.mp labels
        exact ((taylorFactorUses_background C γ x factor) hnone).elim
      · obtain ⟨v, _, factor⟩ := List.mem_flatMap.mp occurrences
        exact ((taylorFactorUsesAt_sameOwner C γ v factor).2.2 hnone).elim
    · unfold terminalBackgroundUses at fixed
      obtain ⟨l, _, signed⟩ := List.mem_flatMap.mp fixed
      obtain ⟨sign, _, rfl⟩ := List.mem_map.mp signed
      cases hnone

/-- The displayed preparation keeps guarded uses. Source: 04-calculus.tex:315–354. -/
theorem displayedPrepare_guarded (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    ∀ R : PacketRequest m n k b, TailUsesGuarded R →
      TailUsesGuarded ((displayedPreparedEvaluationMap F C γ scaleCoeff scaleRep).prepare R) := by
  intro R hR
  change ∀ u ∈ displayedSourceUses F C γ scaleCoeff R,
    u.backgroundNode = none →
      u.owner.val = u.label.1.val ∨
        (u.owner.val + 1 = u.label.1.val ∧ u.region = .fringe) ∨ u.label.1.val = m
  intro u hu hnone
  exact displayedSourceUses_guarded F C γ scaleCoeff hR hu hnone

#print axioms displayedPrepare_guarded

end Hilbert16.OwningSymbols
