import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
import Hilbert16.ExponentialMonomial.DisplayedRawInput
import Hilbert16.ExponentialMonomial.DisplayedSources
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesLeft
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.SourceControls.BaseRawInputOrigins
import Hilbert16.IndependentDerivatives.SourceControls.DisplayedLabelBounds
import Hilbert16.IndependentDerivatives.SourceControls.DisplayedTailSources
import Hilbert16.IndependentDerivatives.SourceControls.MonomialSubtreeCore
import Hilbert16.IndependentDerivatives.SourceControls.MonomialSubtreeSources
import Hilbert16.IndependentDerivatives.SourceControls.Pending.DisplayedTailSourceFactors
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.OwningSymbols.MonomialTail
import Hilbert16.OwningSymbols.Pending.DisplayedBoundsLoss
import Hilbert16.OwningSymbols.Pending.DisplayedPrepareItemFits
import Hilbert16.OwningSymbols.Pending.DisplayedPrepareMono
import Hilbert16.OwningSymbols.Pending.DisplayedPrepareTail
import Hilbert16.OwningSymbols.Pending.DisplayedRawFormula
import Hilbert16.OwningSymbols.Pending.OpenDisplayedPrepareFloor
import Hilbert16.OwningSymbols.Pending.PreparedSubtreeTail
import Hilbert16.OwningSymbols.Pending.TailBoundsRestrict
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.Pending.BoundsTransfer
/-! # Analytic bounds on a displayed monomial subtree

Source: 03-separation.tex:174–204; 04-calculus.tex:101–127,315–354,407–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols
  Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem monomialSubtree_jet_under
    (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : 0 < p.val) (gamma : Space m)
    (hgamma : ∀ j : Fin m, j.val < p.val → gamma j = 0)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j l, OrdinaryCoefficient n b (scaleCoeff sign j l))
    {R W : PacketRequest m n k b} (hR : PrefixTailRequest p 0 R)
    (hsrc : (displayedSourceRequest F C gamma scaleCoeff scaleRep
      (tailRequested p 0 R)).Refines W)
    {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (alpha : PacketLabel m) (hpre : UnderPrefix p 0 alpha) :
    (((displayedMonomialTailCoreOf C D p hp gamma hgamma scaleCoeff scaleRep).evaluate
      R hR W hsrc T E).raw sign alpha).jet =
      ((displayedTailEvaluationOfBase C gamma scaleCoeff scaleRep hsrc E).raw sign alpha).jet := by
  exact (preparedSubtreeTailCoreOf_jet_under C D
      (displayedPreparedEvaluationMap F C gamma scaleCoeff scaleRep)
      (displayedDomainsStable C gamma scaleCoeff scaleRep) p hp 0
      (displayedPrepare_guarded C gamma scaleCoeff scaleRep)
      (fun sign alpha hpre hm =>
        displayedRaw_formula_under C gamma scaleCoeff scaleRep p hp sign alpha hpre hm)
      rfl (displayedBounds_linearLoss C gamma scaleCoeff scaleRep)
      (displayedPrepare_mono C gamma scaleCoeff scaleRep)
      (displayedPrepare_itemFits C gamma scaleCoeff scaleRep p)
      (displayedPrepare_open_floor C C.labelDomains_open C.useDomains_open
        C.transitionDomains_open gamma scaleCoeff scaleRep p)
      (fun sign => displayedRaw_onPath C gamma scaleCoeff scaleRep p hp hgamma sign)
      hR hsrc E sign alpha hpre).trans
    ((displayedOverlay_agreement F C gamma scaleCoeff scaleRep hsrc E).raw_jet
      sign alpha).symm

private theorem monomialSubtree_jet_outside
    (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : 0 < p.val) (gamma : Space m)
    (hgamma : ∀ j : Fin m, j.val < p.val → gamma j = 0)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j l, OrdinaryCoefficient n b (scaleCoeff sign j l))
    {R W : PacketRequest m n k b} (hR : PrefixTailRequest p 0 R)
    (hsrc : (displayedSourceRequest F C gamma scaleCoeff scaleRep
      (tailRequested p 0 R)).Refines W)
    {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (alpha : PacketLabel m) (hpre : ¬ UnderPrefix p 0 alpha) :
    (((displayedMonomialTailCoreOf C D p hp gamma hgamma scaleCoeff scaleRep).evaluate
      R hR W hsrc T E).raw sign alpha).jet = fun _ _ => 0 :=
  preparedSubtreeTailCoreOf_jet_outside C D
      (displayedPreparedEvaluationMap F C gamma scaleCoeff scaleRep)
      (displayedDomainsStable C gamma scaleCoeff scaleRep) p hp 0
      (displayedPrepare_guarded C gamma scaleCoeff scaleRep)
      (fun sign alpha hpre hm =>
        displayedRaw_formula_under C gamma scaleCoeff scaleRep p hp sign alpha hpre hm)
      rfl (displayedBounds_linearLoss C gamma scaleCoeff scaleRep)
      (displayedPrepare_mono C gamma scaleCoeff scaleRep)
      (displayedPrepare_itemFits C gamma scaleCoeff scaleRep p)
      (displayedPrepare_open_floor C C.labelDomains_open C.useDomains_open
        C.transitionDomains_open gamma scaleCoeff scaleRep p)
      (fun sign => displayedRaw_onPath C gamma scaleCoeff scaleRep p hp hgamma sign)
      hR hsrc E sign alpha hpre

private theorem monomialSubtree_domain_under
    (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : 0 < p.val) (gamma : Space m)
    (hgamma : ∀ j : Fin m, j.val < p.val → gamma j = 0)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j l, OrdinaryCoefficient n b (scaleCoeff sign j l))
    {R W : PacketRequest m n k b} (hR : PrefixTailRequest p 0 R)
    (hsrc : (displayedSourceRequest F C gamma scaleCoeff scaleRep
      (tailRequested p 0 R)).Refines W)
    {T : PacketTest F n b W} (E : PacketEvaluation C T)
    (sign : Bool) (alpha : PacketLabel m) (hpre : UnderPrefix p 0 alpha) :
    ((displayedMonomialTailCoreOf C D p hp gamma hgamma scaleCoeff scaleRep).evaluate
      R hR W hsrc T E).domain sign alpha =
      (displayedTailEvaluationOfBase C gamma scaleCoeff scaleRep hsrc E).domain sign alpha := by
  classical
  change (if UnderPrefix p 0 alpha then _ else Set.univ) = _
  rw [if_pos hpre]
  rfl

/-- Restrict all analytic label bounds and the entire original-source list
from the same displayed raw input. The prefix retains the displayed jets and
domains; outside it the jets and source list vanish.
Source: 03-separation.tex:174–204; 04-calculus.tex:101–127,315–354,407–489. -/
def displayedMonomialTailLabelBoundsOfBase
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
    (H : DisplayedBaseRawInputWithOrigins C gamma scaleCoeff scaleRep hsrc ι A E B) :
    TailLabelBoundsOn (tailRequested p 0 R)
      (displayedMonomialTailCoreOf C D p hp gamma hgamma scaleCoeff scaleRep).atlas A E B
      (fun i => (displayedMonomialTailCoreOf C D p hp gamma hgamma scaleCoeff scaleRep).evaluate
        R hR W hsrc (A.test i) (E i)) := by
  classical
  let P := displayedTailLabelBoundsOfBase C gamma scaleCoeff scaleRep hsrc A E B H
  have hdata : P.constant = max B.constant H.C_raw ∧
      P.threshold = ⟨B.threshold.comparisons ++ H.rawThreshold.comparisons⟩ ∧
      P.lossFactor = H.lossFactor ∧ P.lossOffset = H.lossShift := by
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hf := (displayedTailSourcesOfBase_source_factors C gamma scaleCoeff scaleRep hsrc A E B H).2.2.2
  have incl := displayedMergeRequest_refines_left F C gamma scaleCoeff scaleRep
    (tailRequested p 0 R) W hsrc
  have sourceIncl := displayedSourceRequest_refines F C gamma scaleCoeff scaleRep (tailRequested p 0 R)
  have back := (sourceIncl.trans hsrc).2.2.2.2.2.2.2.2.2.2.1
  let T := displayedMonomialTailCoreOf C D p hp gamma hgamma scaleCoeff scaleRep
  have move (i : ι) := (A.test i).ownerRegion_onTail_mono
    (h := (displayedTailEvaluationOfBase C gamma scaleCoeff scaleRep hsrc (E i)).room)
    (h' := (T.evaluate R hR W hsrc (A.test i) (E i)).room) back
  have orig (i : ι) := (A.test i).ownerRegion_onTail_subset
    (T.evaluate R hR W hsrc (A.test i) (E i)).room
  have hlabel : ∀ sign alpha, (tailRequested p 0 R).RequestedMainLabel sign alpha →
      (displayedMergeRequest F C gamma scaleCoeff scaleRep (tailRequested p 0 R) W).RequestedMainLabel
        sign alpha := fun _ _ ha => tail_requested_inclusion incl.1 incl.2.2.2.1 ha
  have hu := fun i sign alpha hpre =>
    monomialSubtree_jet_under C D p hp gamma hgamma scaleCoeff scaleRep hR hsrc
      (E i) sign alpha hpre
  have ho := fun i sign alpha hpre =>
    monomialSubtree_jet_outside C D p hp gamma hgamma scaleCoeff scaleRep hR hsrc
      (E i) sign alpha hpre
  have hd := fun i sign alpha hpre =>
    monomialSubtree_domain_under C D p hp gamma hgamma scaleCoeff scaleRep hR hsrc
      (E i) sign alpha hpre
  refine {
    constant := max B.constant H.C_raw
    constant_positive := B.constant_positive.trans_le (le_max_left _ _)
    threshold := ⟨B.threshold.comparisons ++ H.rawThreshold.comparisons⟩
    threshold_expressions := by simpa only [hdata.2.1] using P.threshold_expressions
    threshold_base := by simpa only [hdata.2.1] using P.threshold_base
    cap_control := by
      intro i j k hij hjk leading free ε hε
      obtain ⟨U, hU⟩ := A.cap_control i j k hij hjk leading free ε hε
      exact ⟨U, fun q u hu hs => hU q u hu ((sub_le_sub_left back _).trans hs)⟩
    coverage := by
      intro i sign alpha z ht used
      by_cases hpre : UnderPrefix p 0 alpha
      · rw [hd i sign alpha hpre]
        exact P.coverage i sign alpha z ⟨(sub_le_sub_left back _).trans ht.1, ht.2⟩
          (tail_demand_inclusion (T := A.test i) incl.1 incl.2.2.2.1 used)
      · change z ∈ (if UnderPrefix p 0 alpha then _ else Set.univ)
        rw [if_neg hpre]
        trivial
    growth := ?_
    side_growth := ?_
    safe_columns := ?_
    sourceCount := H.rawSourceCount
    sourcePrecision := min B.sourcePrecision H.rawSourcePrecision
    sourcePrecision_positive := lt_min B.sourcePrecision_positive H.rawSourcePrecision_positive
    sources := displayedMonomialTailSourcesOfBase C D p hp gamma hgamma scaleCoeff scaleRep
      hR hsrc A E B H
    source_count := ?_
    source_precision := ?_
    source_prefactor := ?_
    source_cost := ?_
    lossFactor := H.lossFactor
    lossFactor_nonnegative := H.raw_loss.factor_nonneg
    lossOffset := H.lossShift
    lossOffset_nonnegative := H.raw_loss.shift_nonneg
    losses := ?_
    join_losses := ?_ }
  · intro i sign j alpha word hw z hz
    by_cases hpre : UnderPrefix p 0 (⟨j.castSucc, alpha⟩ : PacketLabel m)
    · rw [hu i sign _ hpre]
      exact P.growth i sign j alpha word hw z
        ⟨⟨move i sign j .band hz.1.1, (sub_le_sub_left back _).trans hz.1.2.1, hz.1.2.2⟩,
          tail_demand_inclusion incl.1 incl.2.2.2.1 (PacketTest.mainDemandAt_mono (move i) hz.2)⟩
    · rw [ho i sign _ hpre, logPlusNorm_zero]
      exact add_nonneg
        (mul_nonneg (B.constant_positive.trans_le (le_max_left _ _)).le
          ((A.test i).geometry.scale_re_positive le_rfl (orig i sign j .band hz.1.1).1).le)
        (mul_nonneg (B.constant_positive.trans_le (le_max_left _ _)).le
          ((A.test i).path.enteringExceptional_nonnegative j))
  · intro i sign j alpha word hw z hz used
    by_cases hpre : UnderPrefix p 0 (⟨j.castSucc, alpha⟩ : PacketLabel m)
    · rw [hu i sign _ hpre]
      exact P.side_growth i sign j alpha word hw z
        ⟨move i sign j .fringe hz.1, (sub_le_sub_left back _).trans hz.2.1, hz.2.2⟩
        (tail_demand_inclusion (T := A.test i) incl.1 incl.2.2.2.1 used)
    · rw [ho i sign _ hpre, logPlusNorm_zero]
      exact mul_nonneg (B.constant_positive.trans_le (le_max_left _ _)).le
        ((A.test i).geometry.scale_re_positive le_rfl (orig i sign j .fringe hz.1).1).le
  · intro i u col sign j alpha word hw z hz point
    by_cases hpre : UnderPrefix p 0 (⟨j.castSucc, alpha⟩ : PacketLabel m)
    · rw [hu i sign _ hpre]
      exact P.safe_columns i u col sign j alpha word hw z
        ⟨⟨move i sign j .band hz.1.1, (sub_le_sub_left back _).trans hz.1.2.1, hz.1.2.2⟩,
          tail_demand_inclusion incl.1 incl.2.2.2.1 (PacketTest.mainDemandAt_mono (move i) hz.2)⟩ point
    · rw [ho i sign _ hpre, logPlusNorm_zero]
      exact mul_nonneg (B.constant_positive.trans_le (le_max_left _ _)).le
        ((A.test i).geometry.scale_re_positive le_rfl (orig i sign j .band hz.1.1).1).le
  · intro i sign j alpha ha word hw direction
    by_cases hpre : UnderPrefix p 0 (⟨j.castSucc, alpha⟩ : PacketLabel m)
    · simpa only [displayedMonomialTailSourcesOfBase, dif_pos hpre, if_pos hpre] using
        (hf i sign j alpha (hlabel _ _ ha) word hw direction).1
    · simp only [displayedMonomialTailSourcesOfBase, dif_neg hpre, if_neg hpre]
      exact Nat.zero_le _
  · intro i sign j alpha ha word hw direction
    by_cases hpre : UnderPrefix p 0 (⟨j.castSucc, alpha⟩ : PacketLabel m)
    · dsimp only [displayedMonomialTailSourcesOfBase]
      rw [dif_pos hpre]
      intro q
      obtain ⟨s, _, _, _, _, _, _, _, _, _, hfloor, _⟩ :=
        (hf i sign j alpha (hlabel _ _ ha) word hw direction).2 q
      exact (min_le_right _ _).trans hfloor
    · dsimp only [displayedMonomialTailSourcesOfBase]
      rw [dif_neg hpre]
      exact fun q => Fin.elim0 q
  · intro i sign j alpha ha word hw direction
    by_cases hpre : UnderPrefix p 0 (⟨j.castSucc, alpha⟩ : PacketLabel m)
    · dsimp only [displayedMonomialTailSourcesOfBase]
      rw [dif_pos hpre]
      intro q
      obtain ⟨s, _, _, _, _, _, _, _, _, _, _, _, hpf, _⟩ :=
        (hf i sign j alpha (hlabel _ _ ha) word hw direction).2 q
      exact hpf.trans (le_max_right _ _)
    · dsimp only [displayedMonomialTailSourcesOfBase]
      rw [dif_neg hpre]
      exact fun q => Fin.elim0 q
  · intro i sign j alpha ha word hw direction
    by_cases hpre : UnderPrefix p 0 (⟨j.castSucc, alpha⟩ : PacketLabel m)
    · dsimp only [displayedMonomialTailSourcesOfBase]
      rw [dif_pos hpre]
      intro q
      obtain ⟨s, _, _, _, _, _, _, _, _, _, _, hfloor, _⟩ :=
        (hf i sign j alpha (hlabel _ _ ha) word hw direction).2 q
      exact (min_le_left _ _).trans hfloor
    · dsimp only [displayedMonomialTailSourcesOfBase]
      rw [dif_neg hpre]
      exact fun q => Fin.elim0 q
  · intro eta c heta hc i sign j z cost hz hnum hscale sign' alpha ha word hw hzd
    by_cases hpre : UnderPrefix p 0 alpha
    · rw [hu i sign' _ hpre]
      have hzd' : z ∈ (displayedTailEvaluationOfBase C gamma scaleCoeff scaleRep
          hsrc (E i)).lossDomain sign' alpha := by
        unfold TailEvalOn.lossDomain at hzd ⊢
        rw [hd i sign' alpha hpre] at hzd
        exact hzd
      simpa only [hdata.2.2.1, hdata.2.2.2] using
        P.losses eta c heta hc i sign j z cost hz hnum hscale sign' alpha
          (tail_loss_inclusion (T := A.test i) incl.1 incl.2.2.2.1 ha) word hw hzd'
    · rw [ho i sign' _ hpre, logPlusNorm_zero]
      have hpos : 0 ≤ eta * cost + c :=
        (add_nonneg (abs_nonneg _) (logPlusNorm_nonneg _)).trans
          (hscale sign j j le_rfl hz)
      exact add_nonneg (mul_nonneg H.raw_loss.factor_nonneg hpos) H.raw_loss.shift_nonneg
  · intro eta c heta hc i j z hjoin sign l alpha hjl ha word hw hz hzd
    by_cases hpre : UnderPrefix p 0 (⟨l.castSucc, alpha⟩ : PacketLabel m)
    · rw [hu i sign _ hpre]
      rw [hd i sign _ hpre] at hzd
      simpa only [hdata.2.2.1, hdata.2.2.2] using
        P.join_losses eta c heta hc i j z hjoin sign l alpha hjl
          (tail_demand_inclusion (T := A.test i) incl.1 incl.2.2.2.1 ha) word hw hz hzd
    · rw [ho i sign _ hpre, logPlusNorm_zero]
      have hpos : 0 ≤ eta * (A.test i).path.joinCost j z.re + c :=
        (add_nonneg (abs_nonneg _) (logPlusNorm_nonneg _)).trans
          (hjoin.2.2.2 sign l l hjl le_rfl hz)
      exact add_nonneg (mul_nonneg H.raw_loss.factor_nonneg hpos) H.raw_loss.shift_nonneg
end Hilbert16.IndependentDerivatives

#print axioms Hilbert16.IndependentDerivatives.displayedMonomialTailLabelBoundsOfBase
