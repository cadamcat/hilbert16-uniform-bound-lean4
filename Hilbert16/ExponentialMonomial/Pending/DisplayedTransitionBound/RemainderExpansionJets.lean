import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.CommonTaylorRooms
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Pending.DisplayedChildrenCommonRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedFiniteSourceExpansion
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.Pending.DisplayedTerminalTermJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.CommonTransitionRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ParentAndChildrenJets
import Hilbert16.ExponentialMonomial.Pending.TaylorPrefixExpansionRegroup
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.Pending.TaylorSourceChildrenExpansion
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.RemainderJets
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.ExponentialMonomial.TerminalTaylorValuation
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.Retest.FormalArray
/-!
# Transition remainder jets as termwise expansion remainders
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Nonterminal transition remainder jets equal the independent jets of the
sum over `displayedTerms` of each term minus its truncated shifted expansion
in a common child room `S` covering `displayedChildrenTerms`. -/
theorem displayedTransitionRemainderJet_eq_nonterminal
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (hnext : t.band.val + 1 < m) {z : ℂ}
    (hz : z ∈ (T.geometry.room t.sign t.band).fringe)
    (cover : T.CoverAt E.domain E.backgroundRawDomain z)
    (R_cur : TaylorRoom C t.sign t.band (displayedTerms C γ t.sign t.band t.prefixValues))
    (hRdom : T.input z ∈ R_cur.domain) (hRlift : R_cur.room.lift = E.lift t.sign t.band)
    (hRjets : ∀ word : List (ComplexDerivativeSlot (n + k)),
      ((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src E).raw
        t.sign ⟨t.band.castSucc, t.prefixValues⟩).jet word z =
        complexIndependentJet word (fun x : ComplexSpace (n + k) =>
          ((displayedTerms C γ t.sign t.band t.prefixValues).map fun τ =>
            τ.value (R_cur.valuation x)).sum) (T.input z))
    {terms : List (TaylorTerm m (t.band.val + 1))}
    (S : TaylorRoom C t.sign ⟨t.band.val + 1, hnext⟩ terms)
    (hSsub : termFactors (displayedChildrenTerms C γ scaleCoeff t hnext) ⊆ termFactors terms)
    (hSdom : T.input z ∈ S.domain)
    (hSlift : S.room.lift = E.lift t.sign ⟨t.band.val + 1, hnext⟩)
    (word : List (ComplexDerivativeSlot (n + k))) :
    let trunc := sourcePrefixTruncation (displayedPacketTree F C γ scaleCoeff)
      t.sign t.band t.prefixValues t.budget
    transitionRemainderJet
      (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src E)
      t trunc.terms word z =
      complexIndependentJet word (fun x : ComplexSpace (n + k) =>
        ((displayedTerms C γ t.sign t.band t.prefixValues).map fun τ =>
          let T_cut := trunc.cutoff + coreKidShift C t.sign t.band.val t.band.isLt τ
          let K := coreChildren C t.sign t.band.val t.band.isLt T_cut
          τ.value (R_cur.valuation x) -
            TaylorSeries.value (S.valuation x) (R_cur.room.scaleValue t.band x)
              (TaylorSeries.truncate trunc.cutoff
                (TaylorSeries.shift (τ.rate t.band)
                  (TaylorSeries.mul [(0, BandExpansion.baseTerm τ)]
                    (TaylorSeries.mul (BandExpansion.factorProduct K τ)
                      (BandExpansion.positiveExpansion F K T_cut τ)))))).sum)
        (T.input z) := by
  intro trunc
  let D : Set (ComplexSpace (n + k)) := R_cur.domain ∩ S.domain
  have hD : IsOpen D := R_cur.domain_open.inter S.domain_open
  have hxD : T.input z ∈ D := ⟨hRdom, hSdom⟩
  have hDRroom : D ⊆ R_cur.room.domain :=
    fun x hx => (R_cur.mem_domain x).mp hx.1 |>.1
  let P : ComplexSpace (n + k) → ℂ := fun x =>
    ((displayedTerms C γ t.sign t.band t.prefixValues).map fun τ =>
      τ.value (R_cur.valuation x)).sum
  let W : ℝ → ComplexSpace (n + k) → ℂ := fun a x =>
    TaylorSeries.weight (R_cur.room.scaleValue t.band x) a
  let Ch : ℝ → ComplexSpace (n + k) → ℂ := fun a x =>
    ((displayedTerms C γ t.sign ⟨t.band.val + 1, hnext⟩
      (Fin.snoc t.prefixValues a)).map fun τ => τ.value (S.valuation x)).sum
  have hPsmooth : ContDiffOn ℝ (⊤ : ℕ∞) P D :=
    (TaylorRoom.subterms_smooth R_cur _ Finset.Subset.rfl).mono inter_subset_left
  have hWsmooth : ∀ a : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (W a) D := fun a =>
    (scaledExponential_smooth R_cur.room (-(a : ℂ)) t.band).mono hDRroom
  have hChsmooth : ∀ a ∈ trunc.terms, ContDiffOn ℝ (⊤ : ℕ∞) (Ch a) D := fun a ha =>
    (TaylorRoom.subterms_smooth S _
      ((termFactors_displayedChild_subset C γ scaleCoeff t hnext ha).trans hSsub)).mono
      inter_subset_right
  have hchild_prod : ∀ a ∈ trunc.terms,
      ((wordSplits word).map fun qp =>
        transitionWeightJet (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src E)
          t.sign t.band a qp.1 z *
          ((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src E).raw
            t.sign (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z).sum =
        complexIndependentJet word (fun x => W a x * Ch a x) (T.input z) := by
    intro a ha
    have hsplit : ((wordSplits word).map fun qp =>
        transitionWeightJet (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src E)
          t.sign t.band a qp.1 z *
          ((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src E).raw
            t.sign (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z) =
        ((wordSplits word).map fun qp =>
          complexIndependentJet qp.1 (W a) (T.input z) *
            complexIndependentJet qp.2 (Ch a) (T.input z)) := by
      refine List.map_congr_left fun qp _ => ?_
      have hw : transitionWeightJet (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src E)
          t.sign t.band a qp.1 z = complexIndependentJet qp.1 (W a) (T.input z) :=
        (transitionWeightJet_eq_complexIndependentJet E t.sign t.band a qp.1
          hz.1 R_cur.room (hDRroom hxD) hRlift).symm
      have hch := displayedChildren_jets_eq_of_subset C γ scaleCoeff scaleRep h_src E
        t ht hnext hz cover S hSsub hSdom hSlift ha qp.2
      rw [hw, hch]
    rw [hsplit, ← complexIndependentJet_mul_all_explicit word (W a) (Ch a) D hD
      (smooth_jets_differentiable (W a) D hD (hWsmooth a))
      (smooth_jets_differentiable (Ch a) D hD (hChsmooth a ha)) (T.input z) hxD]
  unfold transitionRemainderJet
  rw [hRjets word, Finset.sum_congr rfl hchild_prod]
  rw [← remainder_jet_expand P trunc.terms (fun a x => W a x * Ch a x) word D hD
    (smooth_jets_differentiable P D hD hPsmooth)
    (fun a ha => smooth_jets_differentiable (fun x => W a x * Ch a x) D hD
      ((hWsmooth a).mul (hChsmooth a ha))) (T.input z) hxD]
  have hfun : (fun x => P x - ∑ a ∈ trunc.terms, W a x * Ch a x) =
      fun x : ComplexSpace (n + k) =>
        ((displayedTerms C γ t.sign t.band t.prefixValues).map fun τ =>
          let T_cut := trunc.cutoff + coreKidShift C t.sign t.band.val t.band.isLt τ
          let K := coreChildren C t.sign t.band.val t.band.isLt T_cut
          τ.value (R_cur.valuation x) -
            TaylorSeries.value (S.valuation x) (R_cur.room.scaleValue t.band x)
              (TaylorSeries.truncate trunc.cutoff
                (TaylorSeries.shift (τ.rate t.band)
                  (TaylorSeries.mul [(0, BandExpansion.baseTerm τ)]
                    (TaylorSeries.mul (BandExpansion.factorProduct K τ)
                      (BandExpansion.positiveExpansion F K T_cut τ)))))).sum := by
    funext x
    have hexp1 := prefixExpansion_value_eq_displayedChildren C γ scaleCoeff t hnext
      (S.valuation x) (R_cur.room.scaleValue t.band x)
    have hexp2 := prefixExpansion_value_eq_displayedTerms_raised (F := F) C γ t.sign
      t.band t.prefixValues trunc.cutoff (S.valuation x) (R_cur.room.scaleValue t.band x)
    dsimp only [P, W, Ch]
    rw [← hexp1, hexp2, list_sum_map_sub]
  rw [hfun]

/-- Terminal transition remainder jets (`hm : t.band.val + 1 = m`) equal the
independent jets of the sum over `displayedTerms` of each term minus its
truncated shifted expansion in `terminalChildValuation C t.sign hm`. -/
theorem displayedTransitionRemainderJet_eq_terminal
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (hm : t.band.val + 1 = m) {z : ℂ}
    (hz : z ∈ (T.geometry.room t.sign t.band).fringe)
    (cover : T.CoverAt E.domain E.backgroundRawDomain z)
    (R_cur : TaylorRoom C t.sign t.band (displayedTerms C γ t.sign t.band t.prefixValues))
    (hRdom : T.input z ∈ R_cur.domain) (hRlift : R_cur.room.lift = E.lift t.sign t.band)
    (hRjets : ∀ word : List (ComplexDerivativeSlot (n + k)),
      ((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src E).raw
        t.sign ⟨t.band.castSucc, t.prefixValues⟩).jet word z =
        complexIndependentJet word (fun x : ComplexSpace (n + k) =>
          ((displayedTerms C γ t.sign t.band t.prefixValues).map fun τ =>
            τ.value (R_cur.valuation x)).sum) (T.input z))
    (word : List (ComplexDerivativeSlot (n + k))) :
    let trunc := sourcePrefixTruncation (displayedPacketTree F C γ scaleCoeff)
      t.sign t.band t.prefixValues t.budget
    transitionRemainderJet
      (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src E)
      t trunc.terms word z =
      complexIndependentJet word (fun x : ComplexSpace (n + k) =>
        ((displayedTerms C γ t.sign t.band t.prefixValues).map fun τ =>
          let T_cut := trunc.cutoff + coreKidShift C t.sign t.band.val t.band.isLt τ
          let K := coreChildren C t.sign t.band.val t.band.isLt T_cut
          τ.value (R_cur.valuation x) -
            TaylorSeries.value (terminalChildValuation C t.sign hm x)
              (R_cur.room.scaleValue t.band x)
              (TaylorSeries.truncate trunc.cutoff
                (TaylorSeries.shift (τ.rate t.band)
                  (TaylorSeries.mul [(0, BandExpansion.baseTerm τ)]
                    (TaylorSeries.mul (BandExpansion.factorProduct K τ)
                      (BandExpansion.positiveExpansion F K T_cut τ)))))).sum)
        (T.input z) := by
  intro trunc
  have hz_dom : z ∈ (T.geometry.room t.sign t.band).domain := hz.1
  have hproj : ordinaryProjection (T.input z) = T.ordinary.value z := by
    funext j
    simp [ordinaryProjection, ordinaryProjectionCLM, PacketTest.input]
  have hxQ : ordinaryProjection (T.input z) ∈ Q.ordinary.larger := by
    rw [hproj]
    exact (T.room_ordinary_range hz_dom).2
  let D : Set (ComplexSpace (n + k)) :=
    R_cur.domain ∩ ordinaryProjection ⁻¹' Q.ordinary.larger
  have hD : IsOpen D := R_cur.domain_open.inter
    (Q.ordinary.larger_open.preimage (ordinaryProjectionCLM n k).continuous)
  have hxD : T.input z ∈ D := ⟨hRdom, hxQ⟩
  have hDRroom : D ⊆ R_cur.room.domain :=
    fun x hx => (R_cur.mem_domain x).mp hx.1 |>.1
  let P : ComplexSpace (n + k) → ℂ := fun x =>
    ((displayedTerms C γ t.sign t.band t.prefixValues).map fun τ =>
      τ.value (R_cur.valuation x)).sum
  let W : ℝ → ComplexSpace (n + k) → ℂ := fun a x =>
    TaylorSeries.weight (R_cur.room.scaleValue t.band x) a
  let Ch : ℝ → ComplexSpace (n + k) → ℂ := fun a x =>
    ((leafTerms C γ t.sign (castLeaf (PacketLabel.child t.band t.prefixValues a) hm)).map
      fun τ => τ.value (terminalTermValuation C t.sign (ordinaryProjection x))).sum
  have hPsmooth : ContDiffOn ℝ (⊤ : ℕ∞) P D :=
    (TaylorRoom.subterms_smooth R_cur _ Finset.Subset.rfl).mono inter_subset_left
  have hWsmooth : ∀ a : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (W a) D := fun a =>
    (scaledExponential_smooth R_cur.room (-(a : ℂ)) t.band).mono hDRroom
  have hChsmooth : ∀ a ∈ trunc.terms, ContDiffOn ℝ (⊤ : ℕ∞) (Ch a) D := fun a ha =>
    (displayedLeafChild_smooth_on C γ scaleCoeff scaleRep h_src t ht hm R_cur.room ha).mono
      inter_subset_right
  have hchild_prod : ∀ a ∈ trunc.terms,
      ((wordSplits word).map fun qp =>
        transitionWeightJet (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src E)
          t.sign t.band a qp.1 z *
          ((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src E).raw
            t.sign (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z).sum =
        complexIndependentJet word (fun x => W a x * Ch a x) (T.input z) := by
    intro a ha
    let u : PacketDomainUse m :=
      PacketDomainUse.mk t.sign (PacketLabel.child t.band t.prefixValues a) none
        t.band PacketRegion.fringe
    have hu : u ∈ displayedSourceUses F C γ scaleCoeff R :=
      mem_sourceUses_of_base F C γ scaleCoeff scaleRep R
        (child_mem_baseUses F C γ scaleCoeff R ht ha)
    have hz_child : z ∈ (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src E).domain
        t.sign (PacketLabel.child t.band t.prefixValues a) :=
      displayed_child_at_fringe C γ scaleCoeff scaleRep h_src E t ht hz cover ha
    have hpos : (PacketLabel.child t.band t.prefixValues a).1.val ≠ 0 :=
      Nat.succ_ne_zero t.band.val
    have hsplit : ((wordSplits word).map fun qp =>
        transitionWeightJet (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src E)
          t.sign t.band a qp.1 z *
          ((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src E).raw
            t.sign (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z) =
        ((wordSplits word).map fun qp =>
          complexIndependentJet qp.1 (W a) (T.input z) *
            complexIndependentJet qp.2 (Ch a) (T.input z)) := by
      refine List.map_congr_left fun qp _ => ?_
      have hw : transitionWeightJet (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src E)
          t.sign t.band a qp.1 z = complexIndependentJet qp.1 (W a) (T.input z) :=
        (transitionWeightJet_eq_complexIndependentJet E t.sign t.band a qp.1
          hz.1 R_cur.room (hDRroom hxD) hRlift).symm
      have hleaf1 := displayedLeafRaw_jet F C γ scaleCoeff scaleRep t.sign
        (PacketLabel.child t.band t.prefixValues a) hm hpos _ T.input
        ((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src E).raw
          t.sign (PacketLabel.child t.band t.prefixValues a)) z hz_child qp.2
      have hleaf2 := displayedLeaf_jets_eq_terminalTermValues C γ scaleCoeff scaleRep
        h_src T u hu rfl hm qp.2 hz_dom
      rw [hw, hleaf1, hleaf2]
    rw [hsplit, ← complexIndependentJet_mul_all_explicit word (W a) (Ch a) D hD
      (smooth_jets_differentiable (W a) D hD (hWsmooth a))
      (smooth_jets_differentiable (Ch a) D hD (hChsmooth a ha)) (T.input z) hxD]
  unfold transitionRemainderJet
  rw [hRjets word, Finset.sum_congr rfl hchild_prod]
  rw [← remainder_jet_expand P trunc.terms (fun a x => W a x * Ch a x) word D hD
    (smooth_jets_differentiable P D hD hPsmooth)
    (fun a ha => smooth_jets_differentiable (fun x => W a x * Ch a x) D hD
      ((hWsmooth a).mul (hChsmooth a ha))) (T.input z) hxD]
  have hfun : (fun x => P x - ∑ a ∈ trunc.terms, W a x * Ch a x) =
      fun x : ComplexSpace (n + k) =>
        ((displayedTerms C γ t.sign t.band t.prefixValues).map fun τ =>
          let T_cut := trunc.cutoff + coreKidShift C t.sign t.band.val t.band.isLt τ
          let K := coreChildren C t.sign t.band.val t.band.isLt T_cut
          τ.value (R_cur.valuation x) -
            TaylorSeries.value (terminalChildValuation C t.sign hm x)
              (R_cur.room.scaleValue t.band x)
              (TaylorSeries.truncate trunc.cutoff
                (TaylorSeries.shift (τ.rate t.band)
                  (TaylorSeries.mul [(0, BandExpansion.baseTerm τ)]
                    (TaylorSeries.mul (BandExpansion.factorProduct K τ)
                      (BandExpansion.positiveExpansion F K T_cut τ)))))).sum := by
    funext x
    have hchild_eq : ∀ a ∈ trunc.terms,
        Ch a x = ((childTermsAt C γ t.sign t.band t.prefixValues a).map fun τ =>
          τ.value (terminalChildValuation C t.sign hm x)).sum := by
      intro a _
      have hsnoc : childTermsAt C γ t.sign t.band t.prefixValues a =
          labelTerms C γ t.sign (t.band.val + 1) t.band.isLt (Fin.snoc t.prefixValues a) := by
        unfold childTermsAt prefixTerms
        rw [labelTerms_succ, Fin.init_snoc, Fin.snoc_last]
      rw [hsnoc]
      exact (labelTerms_eval_eq_leafTerms_of_eq C γ t.sign hm t.band.isLt
        (Fin.snoc t.prefixValues a) x).symm
    have hexp1 := prefixExpansion_value_eq_sourceChildren C γ scaleCoeff t
      (terminalChildValuation C t.sign hm x) (R_cur.room.scaleValue t.band x)
    have hexp2 := prefixExpansion_value_eq_displayedTerms_raised (F := F) C γ t.sign
      t.band t.prefixValues trunc.cutoff (terminalChildValuation C t.sign hm x)
      (R_cur.room.scaleValue t.band x)
    dsimp only [P, W]
    have hsum_eq : (∑ a ∈ trunc.terms, TaylorSeries.weight (R_cur.room.scaleValue t.band x) a * Ch a x) =
        ∑ a ∈ trunc.terms, TaylorSeries.weight (R_cur.room.scaleValue t.band x) a *
          ((childTermsAt C γ t.sign t.band t.prefixValues a).map fun τ =>
            τ.value (terminalChildValuation C t.sign hm x)).sum :=
      Finset.sum_congr rfl fun a ha => by rw [hchild_eq a ha]
    rw [hsum_eq, ← hexp1, hexp2, list_sum_map_sub]
  rw [hfun]

end Hilbert16.ExponentialMonomial
