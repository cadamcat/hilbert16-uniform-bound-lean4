import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.CoefficientExpansionData
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.MasterChildRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ParentAndChildrenJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalDeepRaisedBridge
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalDeepSeriesRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalDeepTermExpansion
import Hilbert16.ExponentialMonomial.Pending.TaylorFactorsWithinBasic
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Terminal term errors at the original source cutoff -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A terminal term minus its actual deep finite expansion is smooth on
the common parent room and the original ordinary coefficient room. -/
theorem terminalTermDeepExpansion_error_smooth
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hm : t.band.val + 1 = m)
    (τ : TaylorTerm m t.band.val) (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues)
    (M : ℝ) (S : TaylorRoom C t.sign t.band (displayedTerms C γ t.sign t.band t.prefixValues)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => τ.value (S.valuation x) -
      TaylorSeries.value (terminalChildValuation C t.sign hm x) (S.room.scaleValue t.band x)
        (BandExpansion.expandTerm F (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) t.band.isLt M τ))
      (S.domain ∩ (ordinaryProjection ⁻¹' Q.ordinary.larger)) := by
  let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
  have hfull := BandExpansion.fullTermSeries_factorsWithin_terminal F kids _ t.band.isLt hm M τ hτ
  have hexpand := (TaylorSeries.factorsWithin_basic _).2.2.2.2.1 M _ hfull
  exact ((TaylorRoom.term_value_smooth S τ (fun f hf => mem_termFactors hτ hf)).mono inter_subset_left).sub
    ((terminalDeepSeries_smooth C γ scaleCoeff scaleRep h_src A E B t ht hm _ hexpand S.room).mono
      (fun x hx => ⟨((S.mem_domain x).mp hx.1).1, hx.2⟩))

/-- At the original source cutoff the raised term has the full deep-term
error estimate. Constants precede all members, words and representatives. -/
theorem terminalRaisedSourceTerm_error_uniform
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hm : t.band.val + 1 = m)
    (τ : TaylorTerm m t.band.val) (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues) :
    let M := (sourcePrefixTruncation (displayedPacketTree F C γ scaleCoeff)
      t.sign t.band t.prefixValues t.budget).cutoff
    let T := M + coreKidShift C t.sign t.band.val t.band.isLt τ
    let K := coreChildren C t.sign t.band.val t.band.isLt T
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      CommonFar A H ∧
      ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        (A.test idx).InWindow B.threshold z.re → H.Ready (A.test idx).path z.re →
        ∀ (S : TaylorRoom C t.sign t.band (displayedTerms C γ t.sign t.band t.prefixValues)),
          S.room.lift = (E idx).lift t.sign t.band → (A.test idx).input z ∈ S.domain →
        SubJetBound (fun x => τ.value (S.valuation x) -
          TaylorSeries.value (terminalChildValuation C t.sign hm x) (S.room.scaleValue t.band x)
            (TaylorSeries.truncate M (TaylorSeries.shift (τ.rate t.band)
              (TaylorSeries.mul [(0, BandExpansion.baseTerm τ)]
                (TaylorSeries.mul (BandExpansion.factorProduct K τ) (BandExpansion.positiveExpansion F K T τ))))))
          ((A.test idx).input z) word (D * Real.exp (-(t.budget + (1 / 2 : ℝ)) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  intro M T K
  have hmargin : t.budget + 1 ≤ M := by
    change t.budget + 1 ≤ max 0 t.budget + 1
    linarith [le_max_right (0 : ℝ) t.budget]
  obtain ⟨H, D, hD, hH, hbound⟩ := terminalTermDeepExpansion_error_uniform
    C γ scaleCoeff scaleRep h_src A E B t ht hm τ hτ M hmargin
  refine ⟨H, D, hD, hH, ?_⟩
  intro idx word hw z hz hb hr S hS hxS
  have hfun : (fun x => τ.value (S.valuation x) -
      TaylorSeries.value (terminalChildValuation C t.sign hm x) (S.room.scaleValue t.band x)
        (TaylorSeries.truncate M (TaylorSeries.shift (τ.rate t.band)
          (TaylorSeries.mul [(0, BandExpansion.baseTerm τ)]
            (TaylorSeries.mul (BandExpansion.factorProduct K τ) (BandExpansion.positiveExpansion F K T τ)))))) =
      fun x => τ.value (S.valuation x) -
        TaylorSeries.value (terminalChildValuation C t.sign hm x) (S.room.scaleValue t.band x)
          (BandExpansion.expandTerm F (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) t.band.isLt M τ) := by
    funext x
    rw [terminalRaisedSource_value_eq_deepExpansion C γ scaleCoeff scaleRep h_src A E B t ht hm
      _ _ τ hτ M le_rfl]
  rw [hfun]
  exact hbound idx word hw z hz hb hr S hS hxS

end Hilbert16.ExponentialMonomial
