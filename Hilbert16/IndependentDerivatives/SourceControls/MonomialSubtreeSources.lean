import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
import Hilbert16.ExponentialMonomial.DisplayedRawInput
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesLeft
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.SourceControls.BaseRawInputOrigins
import Hilbert16.IndependentDerivatives.SourceControls.DisplayedTailSources
import Hilbert16.IndependentDerivatives.SourceControls.MonomialSubtreeCore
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
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.Pending.BoundsTransfer
/-! # Original sources of a displayed monomial subtree

Source: 03-separation.tex:174–204; 04-calculus.tex:101–127,315–354,407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols
  Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Under the retained prefix, copy the entire displayed decomposition from
one raw input, with each original source unchanged. Outside it the defect is
zero and the source list is empty.
Source: 03-separation.tex:174–204; 04-calculus.tex:101–127,315–354,407–452. -/
def displayedMonomialTailSourcesOfBase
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
    (H : DisplayedBaseRawInputWithOrigins C gamma scaleCoeff scaleRep hsrc ι A E B)
    (i : ι) (sign : Bool) (j : Fin m) (alpha : Space j.val)
    (ha : (tailRequested p 0 R).RequestedMainLabel sign ⟨j.castSucc, alpha⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hw : word ∈ (tailRequested p 0 R).derivatives)
    (direction : DefectDirection (n + k)) :
    TailSourcesOn
      ((displayedMonomialTailCoreOf C D p hp gamma hgamma scaleCoeff scaleRep).evaluate
        R hR W hsrc (A.test i) (E i))
      sign j alpha word direction ⟨B.threshold.comparisons ++ H.rawThreshold.comparisons⟩ := by
  classical
  let T := displayedMonomialTailCoreOf C D p hp gamma hgamma scaleCoeff scaleRep
  let M := displayedPreparedEvaluationMap F C gamma scaleCoeff scaleRep
  by_cases hpre : UnderPrefix p 0 (⟨j.castSucc, alpha⟩ : PacketLabel m)
  · have incl := displayedMergeRequest_refines_left F C gamma scaleCoeff scaleRep
      (tailRequested p 0 R) W hsrc
    have hlabel :
        (displayedMergeRequest F C gamma scaleCoeff scaleRep (tailRequested p 0 R) W).RequestedMainLabel
          sign ⟨j.castSucc, alpha⟩ :=
      tail_requested_inclusion incl.1 incl.2.2.2.1 ha
    have back := incl.2.2.2.2.2.2.2.2.2.2.1
    let src := displayedTailSourcesOfBase C gamma scaleCoeff scaleRep hsrc A E B H
      i sign j alpha hlabel word hw direction
    have hjet : ((T.evaluate R hR W hsrc (A.test i) (E i)).raw sign
        ⟨j.castSucc, alpha⟩).jet =
        ((displayedTailEvaluationOfBase C gamma scaleCoeff scaleRep hsrc (E i)).raw
          sign ⟨j.castSucc, alpha⟩).jet := by
      have ht := preparedSubtreeTailCoreOf_jet_under C D M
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
        hR hsrc (E i) sign ⟨j.castSucc, alpha⟩ hpre
      exact ht.trans
        ((displayedOverlay_agreement F C gamma scaleCoeff scaleRep hsrc (E i)).raw_jet
          sign ⟨j.castSucc, alpha⟩).symm
    dsimp only [T] at hjet
    let L := displayedTailEvaluationOfBase C gamma scaleCoeff scaleRep hsrc (E i)
    let cut : RateThreshold m := ⟨B.threshold.comparisons ++ H.rawThreshold.comparisons⟩
    have region : ((A.test i).onTail (tailRequested p 0 R)
        (T.evaluate R hR W hsrc (A.test i) (E i)).room).mainRegion (tailRequested p 0 R)
        cut sign j alpha ⊆
        ((A.test i).onTail (displayedMergeRequest F C gamma scaleCoeff scaleRep
          (tailRequested p 0 R) W) L.room).mainRegion (displayedMergeRequest F C gamma
            scaleCoeff scaleRep (tailRequested p 0 R) W) cut sign j alpha :=
      by
        intro z hz
        have move := (A.test i).ownerRegion_onTail_mono (h := L.room)
          (h' := (T.evaluate R hR W hsrc (A.test i) (E i)).room) back
        exact ⟨⟨move sign j .band hz.1.1, (sub_le_sub_left back _).trans hz.1.2.1, hz.1.2.2⟩,
          tail_demand_inclusion incl.1 incl.2.2.2.1 (PacketTest.mainDemandAt_mono move hz.2)⟩
    have dom : (T.evaluate R hR W hsrc (A.test i) (E i)).domain sign ⟨j.castSucc, alpha⟩ =
        L.domain sign ⟨j.castSucc, alpha⟩ := by
      change (if UnderPrefix p 0 ⟨j.castSucc, alpha⟩ then _ else Set.univ) = _
      rw [if_pos hpre]
      rfl
    exact {
      count := src.count
      cutoff := src.cutoff
      source := src.source
      domain := fun _ hz => dom.symm ▸ src.domain (region hz)
      exact_sum := fun z hz => by
        simpa only [liftedDefect, hjet] using src.exact_sum z (region hz)
      root_count := src.root_count }
  · have hjet : ((T.evaluate R hR W hsrc (A.test i) (E i)).raw sign
        ⟨j.castSucc, alpha⟩).jet = fun _ _ => 0 :=
      preparedSubtreeTailCoreOf_jet_outside C D M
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
        hR hsrc (E i) sign ⟨j.castSucc, alpha⟩ hpre
    dsimp only [T] at hjet
    exact {
      count := 0
      cutoff := Fin.elim0
      source := fun q => Fin.elim0 q
      domain := by
        change _ ⊆ (if UnderPrefix p 0 ⟨j.castSucc, alpha⟩ then _ else Set.univ)
        rw [if_neg hpre]
        exact Set.subset_univ _
      exact_sum := fun z _ => by
        cases direction <;> simp [liftedDefect, hjet]
      root_count := fun _ => rfl }


#print axioms displayedMonomialTailSourcesOfBase

end Hilbert16.IndependentDerivatives
