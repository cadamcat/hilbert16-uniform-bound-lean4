import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.CommonTaylorRooms
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedPointGrowth
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.ExponentialOrdinary
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Pending.DisplayedChildrenCommonRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedFiniteSourceExpansion
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.Pending.DisplayedNonrootCommonJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTerminalTermJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.CommonTransitionRoom
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.Pending.TerminalTaylorValues
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.TaylorCoverage
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.ExponentialMonomial.TerminalTaylorValuation
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.LateralMonomial
import Hilbert16.PacketCalculus.OrdinaryArithmetic
import Hilbert16.Retest.FormalArray
/-!
# Common parent and child valuations for displayed transition remainders
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem exists_displayedLabel_commonRoom
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (sign : Bool) (j : Fin m) (α : Space j.val) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain)
    (hzD : z ∈ (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src E).domain
      sign ⟨j.castSucc, α⟩) :
    ∃ R_cur : TaylorRoom C sign j (displayedTerms C γ sign j α),
      T.input z ∈ R_cur.domain ∧ R_cur.room.lift = E.lift sign j ∧
        ∀ word : List (ComplexDerivativeSlot (n + k)),
          ((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src E).raw
            sign ⟨j.castSucc, α⟩).jet word z =
            complexIndependentJet word (fun x : ComplexSpace (n + k) =>
              ((displayedTerms C γ sign j α).map fun τ =>
                τ.value (R_cur.valuation x)).sum) (T.input z) := by
  obtain ⟨rep⟩ := taylorLifted_coverage_at E sign j (displayedTerms C γ sign j α) hz
    (displayed_factor_mem F C γ scaleCoeff scaleRep h_src E (sign := sign) (j := j) (α := α) hzD)
  refine ⟨rep.representative, rep.contains, rep.same_lift, ?_⟩
  intro word
  by_cases h0 : j.val = 0
  · have hjF : j = C.firstBand := Fin.ext (h0.trans C.firstBand_zero.symm)
    subst hjF
    have hterms : displayedTerms C γ sign C.firstBand α = [TaylorTerm.monomial γ] := by
      simp [displayedTerms, h0]
    have hraw := displayedRaw_of_root F C γ scaleCoeff scaleRep sign ⟨C.firstBand.castSucc, α⟩ h0
    have hrawlift : ((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src E).raw
        sign ⟨C.firstBand.castSucc, α⟩).lift = E.lift sign C.firstBand :=
      (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src E).raw_lift sign C.firstBand α
    have hxroom : T.input z ∈ rep.representative.room.domain :=
      (rep.representative.mem_domain (T.input z)).mp rep.contains |>.1
    have hjet := liftedEvaluation_jet_eq_rep_of_eq hraw
      ((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src E).raw
        sign ⟨C.firstBand.castSucc, α⟩) hzD
      (⟨sign, rep.representative.room⟩ : (symmetricMonomial C γ).Representative)
      (rep.same_lift.trans hrawlift.symm) hxroom word
    rw [hjet]
    have hfun : (fun x : ComplexSpace (n + k) =>
        ((displayedTerms C γ sign C.firstBand α).map fun τ =>
          τ.value (rep.representative.valuation x)).sum) =
        rep.representative.room.monomialValue γ := by
      funext x
      have hmap : ((displayedTerms C γ sign C.firstBand α).map fun τ =>
          τ.value (rep.representative.valuation x)) =
          [(TaylorTerm.monomial γ : TaylorTerm m C.firstBand.val).value
            (rep.representative.valuation x)] := by
        exact congrArg (List.map fun τ => τ.value (rep.representative.valuation x)) hterms
      rw [hmap]
      simp only [List.sum_cons, List.sum_nil, add_zero]
      exact TaylorRoom.monomial_value_local rep.representative
        (fun l hl => absurd hl (by
          have : C.firstBand.val ≤ l.val := by omega
          exact not_lt.mpr this)) x
    rw [hfun]
    rfl
  · exact displayedNonroot_jets_eq_commonTaylorValues C γ scaleCoeff scaleRep h_src E
      sign j h0 α (displayedTerms C γ sign j α) rep.representative Finset.Subset.rfl
      rep.same_lift hzD rep.contains word

/-- At a fringe point of a requested transition `t ∈ R.transitions`, the parent
displayed raw has a common `TaylorRoom` representing all its jets. -/
theorem exists_displayedParent_commonRoom
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) {z : ℂ}
    (hz : z ∈ (T.geometry.room t.sign t.band).fringe)
    (cover : T.CoverAt E.domain E.backgroundRawDomain z) :
    ∃ R_cur : TaylorRoom C t.sign t.band (displayedTerms C γ t.sign t.band t.prefixValues),
      T.input z ∈ R_cur.domain ∧ R_cur.room.lift = E.lift t.sign t.band ∧
        ∀ word : List (ComplexDerivativeSlot (n + k)),
          ((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src E).raw
            t.sign ⟨t.band.castSucc, t.prefixValues⟩).jet word z =
            complexIndependentJet word (fun x : ComplexSpace (n + k) =>
              ((displayedTerms C γ t.sign t.band t.prefixValues).map fun τ =>
                τ.value (R_cur.valuation x)).sum) (T.input z) := by
  have hz_dom : z ∈ (T.geometry.room t.sign t.band).domain := hz.1
  let u_parent : PacketDomainUse m :=
    PacketDomainUse.mk t.sign ⟨t.band.castSucc, t.prefixValues⟩ none t.band PacketRegion.band
  have hu_base : u_parent ∈ displayedBaseUses F C γ scaleCoeff R :=
    parent_mem_baseUses F C γ scaleCoeff R ht
  have hu_src : u_parent ∈ (displayedSourceRequest F C γ scaleCoeff scaleRep R).domainUses :=
    mem_sourceUses_of_base F C γ scaleCoeff scaleRep R hu_base
  have hzD : z ∈ (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src E).domain
      t.sign ⟨t.band.castSucc, t.prefixValues⟩ :=
    (displayedEvaluationOfBase_coverAt F C γ scaleCoeff scaleRep h_src E cover).1 _ _
      (Or.inr ⟨u_parent, hu_src, rfl, rfl, rfl, Or.inl rfl,
        BandRoom.fringe_subset_belowSide _ ⟨T.mem_weaken_domain_of_backstep
          (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src) rfl hz.1, hz.2⟩⟩)
  exact exists_displayedLabel_commonRoom C γ scaleCoeff scaleRep h_src E
    t.sign t.band t.prefixValues hz_dom hzD

/-- Common terminal child valuation at depth `d' = m`, reading the ordinary
background-atlas coefficients at `ordinaryProjection x`. -/
def terminalChildValuation (C : PacketCore Tag F n b) (sign : Bool) {d' : ℕ}
    (hm : d' = m) (x : ComplexSpace (n + k)) : TermValuation m d' where
  factor f := ((C.backgroundAtlas f.1).coefficient sign
    (fun i => f.2 (Fin.cast hm.symm i))).value (ordinaryProjection x)
  background l := ((C.backgroundAtlas l).coefficient sign 0).value (ordinaryProjection x)
  scale _ := 0

theorem labelTerms_eval_eq_leafTerms_of_eq
    (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool)
    {d' : ℕ} (hm : d' = m) (hd' : d' ≤ m) (α' : Space d') (x : ComplexSpace (n + k)) :
    ((labelTerms C γ sign d' hd' α').map fun τ =>
      τ.value (terminalChildValuation C sign hm x)).sum =
    ((leafTerms C γ sign (fun i => α' (Fin.cast hm.symm i))).map fun τ =>
      τ.value (terminalTermValuation C sign (ordinaryProjection x))).sum := by
  subst hm
  rfl

theorem termFactors_displayedChild_subset
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (t : TransitionRequest m) (hnext : t.band.val + 1 < m) {a : ℝ}
    (ha : a ∈ (sourcePrefixTruncation (displayedPacketTree F C γ scaleCoeff)
      t.sign t.band t.prefixValues t.budget).terms) :
    termFactors (displayedTerms C γ t.sign ⟨t.band.val + 1, hnext⟩ (Fin.snoc t.prefixValues a)) ⊆
      termFactors (displayedChildrenTerms C γ scaleCoeff t hnext) := by
  intro x hx
  rw [termFactors, List.mem_toFinset, List.mem_flatMap] at hx
  obtain ⟨τ, hτ, hf⟩ := hx
  rw [displayedChildrenTerms, termFactors, List.mem_toFinset, List.mem_flatMap]
  refine ⟨τ, List.mem_flatMap.mpr ⟨a, Finset.mem_toList.mpr ha, hτ⟩, hf⟩

theorem displayedChildren_jets_eq_of_subset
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
    {terms : List (TaylorTerm m (t.band.val + 1))}
    (S : TaylorRoom C t.sign ⟨t.band.val + 1, hnext⟩ terms)
    (hsub : termFactors (displayedChildrenTerms C γ scaleCoeff t hnext) ⊆ termFactors terms)
    (hSdom : T.input z ∈ S.domain)
    (hSlift : S.room.lift = E.lift t.sign ⟨t.band.val + 1, hnext⟩)
    {a : ℝ} (ha : a ∈ (sourcePrefixTruncation (displayedPacketTree F C γ scaleCoeff)
      t.sign t.band t.prefixValues t.budget).terms)
    (word : List (ComplexDerivativeSlot (n + k))) :
    ((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src E).raw
      t.sign (PacketLabel.child t.band t.prefixValues a)).jet word z =
      complexIndependentJet word (fun x : ComplexSpace (n + k) =>
        ((displayedTerms C γ t.sign ⟨t.band.val + 1, hnext⟩
          (Fin.snoc t.prefixValues a)).map fun τ => τ.value (S.valuation x)).sum)
        (T.input z) := by
  let band : Fin m := ⟨t.band.val + 1, hnext⟩
  let α : Space band.val := Fin.snoc t.prefixValues a
  have hzmem : z ∈ (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src E).domain
      t.sign ⟨band.castSucc, α⟩ :=
    displayed_child_at_fringe C γ scaleCoeff scaleRep h_src E t ht hz cover ha
  have hfac : termFactors (displayedTerms C γ t.sign band α) ⊆ termFactors terms :=
    (termFactors_displayedChild_subset C γ scaleCoeff t hnext ha).trans hsub
  exact displayedNonroot_jets_eq_commonTaylorValues C γ scaleCoeff scaleRep h_src E t.sign band
    (by simp only [band]; omega) α terms S hfac hSlift hzmem hSdom word

theorem displayedLeafChild_smooth_on
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (hm : t.band.val + 1 = m)
    (s : CurrentRoom C t.sign t.band)
    {a : ℝ} (ha : a ∈ (sourcePrefixTruncation (displayedPacketTree F C γ scaleCoeff)
      t.sign t.band t.prefixValues t.budget).terms) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : ComplexSpace (n + k) =>
        ((leafTerms C γ t.sign (castLeaf (PacketLabel.child t.band t.prefixValues a) hm)).map
          fun τ => τ.value (terminalTermValuation C t.sign (ordinaryProjection x))).sum)
      (ordinaryProjection ⁻¹' Q.ordinary.larger) := by
  let u : PacketDomainUse m :=
    PacketDomainUse.mk t.sign (PacketLabel.child t.band t.prefixValues a) none
      t.band PacketRegion.fringe
  have hu : u ∈ displayedSourceUses F C γ scaleCoeff R :=
    mem_sourceUses_of_base F C γ scaleCoeff scaleRep R
      (child_mem_baseUses F C γ scaleCoeff R ht ha)
  have hroomRefine : Q.ordinary.larger ⊆
      (displayedSourceRoom F C γ scaleCoeff scaleRep R).larger :=
    h_src.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsub : (ordinaryProjection (k := k) ⁻¹' Q.ordinary.larger : Set (ComplexSpace (n + k))) ⊆
      ordinaryProjection (k := k) ⁻¹'
        (leafOrdinary C t.sign
          (leafTerms C γ t.sign (castLeaf (PacketLabel.child t.band t.prefixValues a) hm))).domain := by
    intro x hx
    have hxSource := hroomRefine hx
    have hxUses := displayedSourceRoom_larger_subset_terminal
      F C γ scaleCoeff scaleRep R hxSource
    have hxUse := displayedTerminalUsesDomain_subset_of_mem
      F C γ scaleCoeff scaleRep hu hxUses
    have hbg : u.backgroundNode = none := rfl
    have hleaf : u.label.1.val = m := hm
    simpa [displayedTerminalUseDomain, hbg, dite_eq_left hleaf, displayedCoeff,
      ordinaryVanish, ordinaryCoefficientRewrite] using hxUse
  have hfun_leaf : (fun x : ComplexSpace (n + k) =>
      ((leafTerms C γ t.sign (castLeaf (PacketLabel.child t.band t.prefixValues a) hm)).map
        fun τ => τ.value (terminalTermValuation C t.sign (ordinaryProjection x))).sum) =
      (ordinaryLifted Tag k
        (leafOrdinary C t.sign
          (leafTerms C γ t.sign (castLeaf (PacketLabel.child t.band t.prefixValues a) hm)))).value
        s.lift := by
    funext x
    exact (leafValue_eq_terminalTermValues C t.sign _ (ordinaryProjection x)).symm
  rw [hfun_leaf]
  exact ((ordinaryLifted Tag k _).smooth s.lift).mono hsub

end Hilbert16.ExponentialMonomial
