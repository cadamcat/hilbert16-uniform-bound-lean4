import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.CommonTaylorRooms
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.CommonTransitionRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepRaisedBridge
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RemainderExpansionJets
import Hilbert16.ExponentialMonomial.Pending.TaylorPrefixExpansionRegroup
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Actual transition jets in the common deep finite expansion -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The original source expansion is the sum of the actual deep term
expansions at every cutoff covered by the source depth. -/
theorem prefixExpansion_value_eq_deepTerms
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (M : ℝ) (hM : M ≤ max 0 t.budget + 1)
    (v : TermValuation m (t.band.val + 1)) (Z : ℂ) :
    let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
    TaylorSeries.value v Z (prefixExpansion (F := F) C γ t.sign t.band t.prefixValues M) =
      ((displayedTerms C γ t.sign t.band t.prefixValues).map fun τ =>
        TaylorSeries.value v Z (BandExpansion.expandTerm F kids t.band.isLt M τ)).sum := by
  intro kids
  rw [prefixExpansion_value_eq_displayedTerms_raised]
  apply congrArg List.sum
  apply List.map_congr_left
  intro τ hτ
  exact raisedSource_value_eq_deepExpansion C γ scaleCoeff scaleRep h_src A E B t ht v Z τ hτ M hM

/-- The original nonterminal transition remainder is exactly the jet of
the sum of actual term errors at the original source cutoff. -/
theorem displayedTransitionRemainderJet_eq_nonterminal_deep
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (hnext : t.band.val + 1 < m) (idx : ι) {z : ℂ}
    (hz : z ∈ ((A.test idx).geometry.room t.sign t.band).fringe)
    (hb : (A.test idx).InWindow B.threshold z.re)
    (S0 : TaylorRoom C t.sign t.band (displayedTerms C γ t.sign t.band t.prefixValues))
    (hx0 : (A.test idx).input z ∈ S0.domain) (hS0 : S0.room.lift = (E idx).lift t.sign t.band)
    (hjets : ∀ word : List (ComplexDerivativeSlot (n + k)),
      ((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E idx)).raw
        t.sign ⟨t.band.castSucc, t.prefixValues⟩).jet word z =
        complexIndependentJet word (fun x : ComplexSpace (n + k) =>
          ((displayedTerms C γ t.sign t.band t.prefixValues).map fun τ => τ.value (S0.valuation x)).sum)
          ((A.test idx).input z))
    {terms : List (TaylorTerm m (t.band.val + 1))}
    (S : TaylorRoom C t.sign ⟨t.band.val + 1, hnext⟩ terms)
    (hsub : termFactors (displayedChildrenTerms C γ scaleCoeff t hnext) ⊆ termFactors terms)
    (hx : (A.test idx).input z ∈ S.domain)
    (hS : S.room.lift = (E idx).lift t.sign ⟨t.band.val + 1, hnext⟩)
    (word : List (ComplexDerivativeSlot (n + k))) :
    let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
    let trunc := sourcePrefixTruncation (displayedPacketTree F C γ scaleCoeff)
      t.sign t.band t.prefixValues t.budget
    transitionRemainderJet (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E idx))
      t trunc.terms word z =
      complexIndependentJet word (fun x : ComplexSpace (n + k) =>
        ((displayedTerms C γ t.sign t.band t.prefixValues).map fun τ =>
          τ.value (S0.valuation x) - TaylorSeries.value (S.valuation x) (S0.room.scaleValue t.band x)
            (BandExpansion.expandTerm F kids t.band.isLt trunc.cutoff τ)).sum) ((A.test idx).input z) := by
  intro kids trunc
  rw [displayedTransitionRemainderJet_eq_nonterminal C γ scaleCoeff scaleRep h_src (E idx)
    t ht hnext hz (B.coverage idx z hb) S0 hx0 hS0 hjets S hsub hx hS word]
  apply congrArg (fun f => complexIndependentJet word f ((A.test idx).input z))
  funext x
  apply congrArg List.sum
  apply List.map_congr_left
  intro τ hτ
  dsimp only
  rw [raisedSource_value_eq_deepExpansion C γ scaleCoeff scaleRep h_src A E B t ht
    _ _ τ hτ trunc.cutoff le_rfl]

end Hilbert16.ExponentialMonomial
