import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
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
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.Pending.TailBoundsRestrict
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Relative source factors on the full monomial subtree bounds

Source: 03-separation.tex:174–204; 04-calculus.tex:288–354,407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols
  Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The selected term and the original have the same join, even when
their band indices are only propositionally equal. Source: 04-calculus.tex:407–429. -/
private theorem subtreeJoinIndex {C : PacketCore Tag F n b} {i j : Fin m}
    {x : SourceMechanism C i} {y : SourceMechanism C j}
    (h : j = i) (e : HEq x y) : y.joinIndex = x.joinIndex := by
  subst j
  rw [eq_of_heq e]

/-- The full subtree bounds retain one half in their common precision and
both source factors, with the original source mechanisms, costs and activity.
Source: 03-separation.tex:174–204; 04-calculus.tex:288–354,407–452. -/
theorem displayedMonomialTailBoundsOfBase_factor_output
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
      (1 / 2) := by
  have hproj : (displayedMonomialTailBoundsOfBase C D p hp gamma hgamma scaleCoeff scaleRep
      hR hsrc A E B H.toDisplayedBaseRawInputWithOrigins).toTailLabelBoundsOn =
      displayedMonomialTailLabelBoundsOfBase C D p hp gamma hgamma scaleCoeff scaleRep
        hR hsrc A E B H.toDisplayedBaseRawInputWithOrigins := rfl
  rw [hproj]
  let T := displayedMonomialTailCoreOf C D p hp gamma hgamma scaleCoeff scaleRep
  have orig (i : ι) := (A.test i).ownerRegion_onTail_subset
    (T.evaluate R hR W hsrc (A.test i) (E i)).room
  have incl := displayedMergeRequest_refines_left F C gamma scaleCoeff scaleRep
    (tailRequested p 0 R) W hsrc
  obtain ⟨_, hres_lt_one, hB_le_res, hf⟩ :=
    displayedTailSourcesOfBase_source_factors C gamma scaleCoeff scaleRep
      hsrc A E B H.toDisplayedBaseRawInputWithOrigins
  refine ⟨by norm_num, ?_, ⟨_, hB_le_res, hres_lt_one, ?_⟩, ?_⟩
  · change (1 / 2 : ℝ) * B.sourcePrecision ≤ min B.sourcePrecision H.rawSourcePrecision
    rw [H.raw_precision_eq]
    refine le_min ?_ ?_
    · exact mul_le_of_le_one_left B.sourcePrecision_positive.le (by norm_num : (1 / 2 : ℝ) ≤ 1)
    · have hhalf : (1 / 2 : ℝ) ≤ (B.joinReserve + 1) / 2 :=
        div_le_div_of_nonneg_right (by linarith [B.joinReserve_positive]) (by norm_num)
      exact mul_le_mul_of_nonneg_right hhalf B.sourcePrecision_positive.le
  · intro i sign j α ha word hw direction
    dsimp only [displayedMonomialTailLabelBoundsOfBase]
    by_cases hpre : UnderPrefix p 0 (⟨j.castSucc, α⟩ : PacketLabel m)
    · dsimp only [displayedMonomialTailSourcesOfBase]
      rw [dif_pos hpre]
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
      rw [dif_neg hpre]
      intro q
      exact Fin.elim0 q
  · intro i sign j α ha word hw direction
    dsimp only [displayedMonomialTailLabelBoundsOfBase]
    by_cases hpre : UnderPrefix p 0 (⟨j.castSucc, α⟩ : PacketLabel m)
    · dsimp only [displayedMonomialTailSourcesOfBase]
      rw [dif_pos hpre]
      intro q
      have hlabel :
          (displayedMergeRequest F C gamma scaleCoeff scaleRep (tailRequested p 0 R) W).RequestedMainLabel
            sign ⟨j.castSucc, α⟩ :=
        tail_requested_inclusion incl.1 incl.2.2.2.1 ha
      obtain ⟨s, hm, hs, hb, hmech, hcost, _, _, hprec, hcostLower, _, _, _, _, hact⟩ :=
        (hf i sign j α hlabel word hw direction).2 q
      exact ⟨s, hm, hs, hb, hmech, hcost, hprec, hcostLower,
        fun _ hz => hact _ (orig i sign j .band hz.1.1.1).1 hz.1.1.2.2 hz.2⟩
    · dsimp only [displayedMonomialTailSourcesOfBase]
      rw [dif_neg hpre]
      intro q
      exact Fin.elim0 q

end Hilbert16.IndependentDerivatives

#print axioms Hilbert16.IndependentDerivatives.displayedMonomialTailBoundsOfBase_factor_output
