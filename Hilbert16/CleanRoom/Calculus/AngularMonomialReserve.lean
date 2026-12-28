import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRetainedDerivativeEstimates
import Hilbert16.CleanRoom.Calculus.AngularTailReserveTransport
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedRawInput
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesLeft
import Hilbert16.ExponentialMonomial.SourceControls.BaseRawInputConstants
import Hilbert16.ExponentialMonomial.SourceControls.BaseRawInputOrigins
import Hilbert16.IndependentDerivatives.SourceControls.DisplayedTailSources
import Hilbert16.IndependentDerivatives.SourceControls.MonomialSubtreeBounds
import Hilbert16.IndependentDerivatives.SourceControls.MonomialSubtreeCore
import Hilbert16.IndependentDerivatives.SourceControls.MonomialSubtreeLabelBounds
import Hilbert16.IndependentDerivatives.SourceControls.MonomialSubtreeSources
import Hilbert16.IndependentDerivatives.SourceControls.Pending.DisplayedTailSourceFactors
import Hilbert16.IndependentDerivatives.SourceControls.Pending.MonomialSubtreeCanonicalTruncation
import Hilbert16.IndependentDerivatives.SourceControls.Pending.MonomialSubtreeFactors
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.Pending.TailBoundsRestrict
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedMonomials
/-! # The source reserve of the original displayed monomial

The full monomial uses the same scale representatives and supported
sources. The cost and cost lower bound are retained, and the precision
is multiplied by a number above the input reserve.
Source: 03-separation.tex:174–205; 04-calculus.tex:288–354,407–452.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols
  Hilbert16.IndependentDerivatives Hilbert16.ExponentialMonomial Hilbert16.RetestCompatibility.DerivativePassive

open private subtreeJoinIndex from Hilbert16.IndependentDerivatives.SourceControls.Pending.MonomialSubtreeFactors

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The selected full monomial bounds retain the fraction of the
original source precision supplied by the input reserve. -/
theorem displayedMonomialTailBoundsOfBase_reserve_output
    (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : 0 < p.val) (gamma : Space m)
    (hgamma : ∀ j : Fin m, j.val < p.val → gamma j = 0)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j l, OrdinaryCoefficient n b (scaleCoeff sign j l))
    {R W : PacketRequest m n k b} (hR : PrefixTailRequest p 0 R)
    (hsrc : (displayedSourceRequest F C gamma scaleCoeff scaleRep
      (tailRequested p 0 R)).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (H : DisplayedBaseRawInputWithConstants C gamma scaleCoeff scaleRep hsrc ι A E B) :
    TailSourceFactorOutput B
      (displayedMonomialTailBoundsOfBase C D p hp gamma hgamma scaleCoeff scaleRep
        hR hsrc A E B H.toDisplayedBaseRawInputWithOrigins).toTailLabelBoundsOn
      B.joinReserve := by
  have hproj : (displayedMonomialTailBoundsOfBase C D p hp gamma hgamma scaleCoeff scaleRep
      hR hsrc A E B H.toDisplayedBaseRawInputWithOrigins).toTailLabelBoundsOn =
      displayedMonomialTailLabelBoundsOfBase C D p hp gamma hgamma scaleCoeff scaleRep
        hR hsrc A E B H.toDisplayedBaseRawInputWithOrigins := rfl
  rw [hproj]
  let T := displayedMonomialTailCoreOf C D p hp gamma hgamma scaleCoeff scaleRep
  have orig (i : ι) := (A.test i).ownerRegion_onTail_subset
    (T.evaluate R hR W hsrc (A.test i) (E i)).room
  have incl := displayedMergeRequest_refines_left F C gamma scaleCoeff scaleRep (tailRequested p 0 R) W hsrc
  obtain ⟨_, hres_lt_one, hB_le_res, hf⟩ :=
    displayedTailSourcesOfBase_source_factors C gamma scaleCoeff scaleRep
      hsrc A E B H.toDisplayedBaseRawInputWithOrigins
  refine ⟨B.joinReserve_positive.le, ?_, ⟨_, hB_le_res, hres_lt_one, ?_⟩, ?_⟩
  · change B.joinReserve * B.sourcePrecision ≤ min B.sourcePrecision H.rawSourcePrecision
    rw [H.raw_precision_eq]
    exact le_min (mul_le_of_le_one_left B.sourcePrecision_positive.le B.joinReserve_lt_one.le)
      (mul_le_mul_of_nonneg_right (by linarith [B.joinReserve_lt_one]) B.sourcePrecision_positive.le)
  · intro i sign j α ha word hw direction
    dsimp only [displayedMonomialTailLabelBoundsOfBase]
    by_cases hpre : UnderPrefix p 0 (⟨j.castSucc, α⟩ : PacketLabel m)
    · dsimp only [displayedMonomialTailSourcesOfBase]
      rw [dite_eq_left hpre]
      intro q node hj
      have hlabel :
          (displayedMergeRequest F C gamma scaleCoeff scaleRep (tailRequested p 0 R) W).RequestedMainLabel
            sign ⟨j.castSucc, α⟩ :=
        tail_requested_inclusion incl.1 incl.2.2.2.1 ha
      obtain ⟨s, hm, hs, hb, hmech, _, _, _, _, _, _, _, _, pay, hact⟩ :=
        (hf i sign j α hlabel word hw direction).2 q
      exact ⟨s, (subtreeJoinIndex hb hmech).trans hj, hm, hs, hb,
        fun _ hz => hact _ (orig i sign j .band hz.1.1.1).1 hz.1.1.2.2 hz.2, pay⟩
    · dsimp only [displayedMonomialTailSourcesOfBase]
      rw [dite_eq_right hpre]
      intro q
      exact Fin.elim0 q
  · intro i sign j α ha word hw direction
    dsimp only [displayedMonomialTailLabelBoundsOfBase]
    by_cases hpre : UnderPrefix p 0 (⟨j.castSucc, α⟩ : PacketLabel m)
    · dsimp only [displayedMonomialTailSourcesOfBase]
      rw [dite_eq_left hpre]
      intro q
      have hlabel :
          (displayedMergeRequest F C gamma scaleCoeff scaleRep (tailRequested p 0 R) W).RequestedMainLabel
            sign ⟨j.castSucc, α⟩ :=
        tail_requested_inclusion incl.1 incl.2.2.2.1 ha
      obtain ⟨s, hm, hs, hb, hmech, hcost, hcostLower, hprec, _, _, _, _, _, _, hact⟩ :=
        (hf i sign j α hlabel word hw direction).2 q
      refine ⟨s, hm, hs, hb, hmech, hcost, ?_, ?_,
        fun _ hz => hact _ (orig i sign j .band hz.1.1.1).1 hz.1.1.2.2 hz.2⟩
      · rw [hprec]
        exact mul_le_mul_of_nonneg_right (by linarith [B.joinReserve_lt_one]) s.term.precision_positive.le
      · rw [hcostLower]
        exact mul_le_of_le_one_left s.term.costLower_positive.le B.joinReserve_lt_one.le
    · dsimp only [displayedMonomialTailSourcesOfBase]
      rw [dite_eq_right hpre]
      intro q
      exact Fin.elim0 q

theorem displayedMonomialTail_truncatedReserveTransport
    (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : 0 < p.val) (gamma : Space m)
    (hgamma : ∀ j : Fin m, j.val < p.val → gamma j = 0)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j l, OrdinaryCoefficient n b (scaleCoeff sign j l)) :
    TruncatedTailReserveTransport
      (displayedMonomialTailCoreOf C D p hp gamma hgamma scaleCoeff scaleRep)
      (fun _ => 1) := by
  intro R hR hG W hW ι A E B K hK hside
  change (displayedSourceRequest F C gamma scaleCoeff scaleRep
    (tailRequested p 0 R)).Refines W at hW
  change PacketLabelGrowth A E (displayedSourceRequest F C gamma scaleCoeff scaleRep
    (tailRequested p 0 R)) K at hK
  change displayedSideNeed F C gamma scaleCoeff (tailRequested p 0 R) K ≤
    R.minimumSideWeight at hside
  have hsideW : displayedSideNeed F C gamma scaleCoeff (tailRequested p 0 R) K ≤
      W.minimumSideWeight := hside.trans hW.2.2.2.2.1
  obtain ⟨H⟩ := displayedBaseRawInput_with_constants C gamma scaleCoeff scaleRep hW
    ι A E B K hK hsideW
  exact ⟨displayedMonomialTailBoundsOfBase C D p hp gamma hgamma scaleCoeff scaleRep
      hR hW A E B H.toDisplayedBaseRawInputWithOrigins,
    by simpa only [pow_one] using (displayedMonomialTailBoundsOfBase_reserve_output C D p hp gamma hgamma
      scaleCoeff scaleRep hR hW A E B H),
    displayedMonomialTailBoundsOfBase_canonical_truncation C D p hp gamma hgamma
      scaleCoeff scaleRep hR hW A E B H.toDisplayedBaseRawInputWithOrigins⟩

/-- The actual owning monomial uses one multiplication of supported
source terms, independently of the finite labels and derivative orders. -/
theorem retainedMonomialCore_reserveTransport (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : 0 < p.val) (gamma : Space m)
    (before : ∀ j : Fin m, j.val < p.val → gamma j = 0) :
    TailReserveTransport (retainedMonomialCore C D p hp gamma before) (fun _ => 1) := by
  intro R hR hG W hW ι A E B K growth side
  obtain ⟨out, measured, _⟩ := displayedMonomialTail_truncatedReserveTransport C D p hp gamma before
    (monomialScaleData C gamma).choose (monomialScaleData C gamma).choose_spec.choose
    R hR hG W hW ι A E B K growth side
  exact ⟨out, measured⟩

#print axioms displayedMonomialTailBoundsOfBase_reserve_output
#print axioms displayedMonomialTail_truncatedReserveTransport
#print axioms retainedMonomialCore_reserveTransport

end Hilbert16.CleanRoom
