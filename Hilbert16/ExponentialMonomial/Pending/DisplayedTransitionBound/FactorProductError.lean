import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.AtlasChildSeries
import Hilbert16.ExponentialMonomial.CoefficientExpansionData
import Hilbert16.ExponentialMonomial.DisplayedFactorTransitionData
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.BackgroundLabelRoomRealization
import Hilbert16.ExponentialMonomial.Pending.BackgroundRoomRealization
import Hilbert16.ExponentialMonomial.Pending.DisplayedDeepBackgroundChildRequest
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.MasterChildRoom
import Hilbert16.ExponentialMonomial.Pending.OrdinaryCoefficientRoomZero
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.Retest.FormalArray
/-!
# Deep factor transition bounds and terminal domain inclusions
-/

noncomputable section

open Classical Set Filter
open scoped Topology

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem packetLabel_eq_leaf_local {m : ℕ} (β : PacketLabel m) (hm : β.1.val = m) :
    β = PacketLabel.leaf m (castLeaf β hm) := by
  rcases β with ⟨⟨d, hd⟩, f⟩; dsimp at hm; subst hm; rfl

theorem factorsWithin_atlasChildSeries {d : ℕ} (l : Fin m) (α : Space d) (children : Finset ℝ) :
    TaylorSeries.FactorsWithin (termFactors (atlasChildTerms l α children))
      (atlasChildSeries l α children) :=
  fun p hp _ hf => mem_termFactors (List.mem_map.mpr ⟨p, hp, rfl⟩) hf

private theorem mem_deepFactor_sourcePrefixTruncation
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b} (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (f : Fin m × Space t.band.val) (hf : f ∈ termFactors (displayedTerms C γ t.sign t.band t.prefixValues))
    (hα : f.2 ≠ 0) {a : ℝ} (ha : a ∈ (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht).kids f.1 f.2) :
    let M := max 0 t.budget + displayedTransitionDepth C γ t
    a ∈ (sourcePrefixTruncation (C.backgroundAtlas f.1).tree t.sign t.band f.2 M).terms := by
  intro M
  dsimp [deepChildren] at ha; rw [dite_eq_left hα, dite_eq_left hf] at ha
  let P := displayedDeepFactorAt C γ scaleCoeff scaleRep h_src A E B t ht f.1 f.2 hα hf
  exact ((sourcePrefixTruncation (C.backgroundAtlas f.1).tree t.sign t.band f.2 M).exact_terms a).mpr
    ⟨((P.truncation.exact_terms a).mp ha).1, P.truncation_terms a ha⟩

/-- The selected deep child of a displayed factor is read on its parent fringe. -/
theorem displayedDeepFactorChild_fringe
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b} (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (f : Fin m × Space t.band.val)
    (hf : f ∈ termFactors (displayedTerms C γ t.sign t.band t.prefixValues))
    {a : ℝ} (ha : a ∈ (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht).kids f.1 f.2) :
    (⟨t.sign, PacketLabel.child t.band f.2 a, some f.1, t.band, .fringe⟩ : PacketDomainUse m) ∈
      (displayedSourceRequest F C γ scaleCoeff scaleRep R).domainUses := by
  by_cases hα : f.2 ≠ 0
  · let M := max 0 t.budget + displayedTransitionDepth C γ t
    let deep : TransitionRequest m := { t with budget := M }
    have hdeep : deep ∈ displayedSourceTransitions C γ R := List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
    have haSource := mem_deepFactor_sourcePrefixTruncation C γ scaleCoeff scaleRep h_src A E B t ht f hf hα ha
    let u : PacketDomainUse m := ⟨t.sign, PacketLabel.child t.band f.2 a, some f.1, t.band, PacketRegion.fringe⟩
    have huBase : u ∈ displayedBaseUses F C γ scaleCoeff R := by
      unfold displayedBaseUses backgroundTransitionUses
      refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨deep, hdeep, ?_⟩))
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, Finset.mem_toList.mpr hf, ?_⟩)
      exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr haSource, rfl⟩
    exact mem_sourceUses_of_base F C γ scaleCoeff scaleRep R huBase
  · have h0 : f.2 = 0 := not_not.mp hα
    dsimp [deepChildren] at ha; rw [dite_eq_right hα] at ha; rw [h0]
    exact displayedDeepBackgroundChild_fringe C γ scaleCoeff scaleRep h_src A E B t ht f.1 ha

/-- Every deep child of an actual parent factor of `displayedTerms` is requested in `displayedSourceRequest`. -/
theorem displayedDeepFactorChild_requested
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b} (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (hnext : t.band.val + 1 < m) (f : Fin m × Space t.band.val)
    (hf : f ∈ termFactors (displayedTerms C γ t.sign t.band t.prefixValues))
    {a : ℝ} (ha : a ∈ (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht).kids f.1 f.2) :
    RequestedBackgroundLabel (displayedSourceRequest F C γ scaleCoeff scaleRep R)
      t.sign ⟨t.band.val + 1, hnext⟩ (Fin.snoc f.2 a) f.1 :=
  ⟨_, displayedDeepFactorChild_fringe C γ scaleCoeff scaleRep h_src A E B t ht f hf ha,
    rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

private theorem terminal_domain_of_sourceUse
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b} (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    (l : Fin m) (sign : Bool) (label : PacketLabel m) (hm : label.1.val = m) (owner : Fin m) (region : PacketRegion)
    (hu : (⟨sign, label, some l, owner, region⟩ : PacketDomainUse m) ∈
      (displayedSourceRequest F C γ scaleCoeff scaleRep R).domainUses) :
    Q.ordinary.larger ⊆ ((C.backgroundAtlas l).coefficient sign (castLeaf label hm)).domain := by
  intro x hx
  have hxUses := displayedSourceRoom_larger_subset_terminal F C γ scaleCoeff scaleRep R (h_src.2.2.2.2.2.2.2.2.2.2.2.2.1 hx)
  simpa [displayedTerminalUseDomain, dite_eq_left hm] using
    displayedTerminalUsesDomain_subset_of_mem F C γ scaleCoeff scaleRep hu hxUses

/-- Every zero-prefix terminal background coefficient domain contains `Q.ordinary.larger`. -/
theorem displayedZeroLeaf_terminal_domain
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b} (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (l : Fin m) (sign : Bool) :
    Q.ordinary.larger ⊆ ((C.backgroundAtlas l).coefficient sign 0).domain := by
  have hu : (⟨sign, PacketLabel.leaf m 0, some l, C.firstBand, PacketRegion.band⟩ : PacketDomainUse m) ∈
      (displayedSourceRequest F C γ scaleCoeff scaleRep R).domainUses := by
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨l, List.mem_finRange l, List.mem_map.mpr ⟨sign, by cases sign <;> simp, rfl⟩⟩))
  have hdom := terminal_domain_of_sourceUse C γ scaleCoeff scaleRep h_src l sign (PacketLabel.leaf m 0) rfl C.firstBand .band hu
  rwa [castLeaf_leaf] at hdom

/-- Every deep background child at a terminal band `t.band.val + 1 = m` has its
ordinary coefficient domain containing `Q.ordinary.larger`. -/
theorem displayedDeepBackgroundChild_terminal_domain
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b} (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (hm : t.band.val + 1 = m) (l : Fin m) {a : ℝ}
    (ha : a ∈ (displayedBackgroundDeepTransition C γ scaleCoeff scaleRep h_src A E B t ht l).truncation.terms) :
    Q.ordinary.larger ⊆ ((C.backgroundAtlas l).coefficient t.sign (castLeaf (PacketLabel.child t.band 0 a) hm)).domain := by
  have hu := displayedDeepBackgroundChild_fringe C γ scaleCoeff scaleRep h_src A E B t ht l ha
  exact terminal_domain_of_sourceUse C γ scaleCoeff scaleRep h_src l t.sign (PacketLabel.child t.band 0 a) hm t.band .fringe hu

/-- Every deep factor child at a terminal band `t.band.val + 1 = m` has its
ordinary coefficient domain containing `Q.ordinary.larger`. -/
theorem displayedDeepFactorChild_terminal_domain
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b} (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (hm : t.band.val + 1 = m) (f : Fin m × Space t.band.val)
    (hf : f ∈ termFactors (displayedTerms C γ t.sign t.band t.prefixValues))
    {a : ℝ} (ha : a ∈ (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht).kids f.1 f.2) :
    Q.ordinary.larger ⊆ ((C.backgroundAtlas f.1).coefficient t.sign (castLeaf (PacketLabel.child t.band f.2 a) hm)).domain := by
  have hu := displayedDeepFactorChild_fringe C γ scaleCoeff scaleRep h_src A E B t ht f hf ha
  exact terminal_domain_of_sourceUse C γ scaleCoeff scaleRep h_src f.1 t.sign (PacketLabel.child t.band f.2 a) hm t.band .fringe hu

#print axioms displayedDeepFactorChild_fringe
#print axioms displayedDeepFactorChild_requested
#print axioms displayedZeroLeaf_terminal_domain
#print axioms displayedDeepFactorChild_terminal_domain

/-- Any ordinary coefficient whose domain contains `Q.ordinary.larger` is smooth on
`ordinaryProjection ⁻¹' Q.ordinary.larger`. -/
theorem ordinaryCoefficient_pullback_smooth
    {c : ComplexOrdinaryGerm b} (A : OrdinaryCoefficient n b c)
    (Q : PacketRequest m n k b) (hdom : Q.ordinary.larger ⊆ A.domain) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ComplexSpace (n + k) => A.value (ordinaryProjection x))
      (ordinaryProjection ⁻¹' Q.ordinary.larger) :=
  ((ordinaryLifted Unit k A).smooth ()).mono (preimage_mono hdom)

theorem lifted_overlap_cast {d : ℕ} {g1 g2 : LiftedFunction Tag d} (h : g1 = g2)
    (r1 : g1.Representative) (r2 : g2.Representative) (htag : g1.tag r1 = g2.tag r2)
    {x : ComplexSpace d} (hx1 : x ∈ g1.domain r1) (hx2 : x ∈ g2.domain r2) :
    g2.value r2 x = g1.value r1 x := by
  subst h; exact g1.overlap r2 r1 htag.symm ⟨hx2, hx1⟩

theorem factor_zero_eq_background_local
    {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m} {terms : List (TaylorTerm m band.val)}
    (R_cur : TaylorRoom C sign band terms) (s : CurrentRoom C sign band)
    (hlift : R_cur.room.lift = s.lift) (l : Fin m)
    (hf : (l, (0 : Space band.val)) ∈ termFactors terms)
    {x : ComplexSpace (n + k)} (hxR : x ∈ R_cur.domain) (hxs : x ∈ s.domain) :
    (R_cur.valuation x).factor (l, 0) = (C.background sign band l).value (s.background l) x := by
  have hval : (R_cur.valuation x).factor (l, 0) = R_cur.factorValue x ⟨(l, 0), hf⟩ := by
    simp [TaylorRoom.valuation, dite_eq_left hf]
  rw [hval]; unfold TaylorRoom.factorValue
  exact lifted_overlap_cast (C.background_raw_identity sign band l) (s.background l)
    (R_cur.factor ⟨(l, 0), hf⟩)
    ((s.background_lift l).trans (hlift.symm.trans (R_cur.factor_lift ⟨(l, 0), hf⟩).symm))
    (((s.mem_domain x).mp hxs).2 l) (((R_cur.mem_domain x).mp hxR).2 ⟨(l, 0), hf⟩)

/-- In the nonterminal case `t.band.val + 1 < m`, each parent factor's deep child series
approximates `(R_cur.valuation x).factor f` up to `B.constant * exp(-M_deep * Re Z)`. -/
theorem factorSeries_deep_subJetBound_nonterminal
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b} (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (hnext : t.band.val + 1 < m) (idx : ι) {z : ℂ}
    (hz : z ∈ ((A.test idx).geometry.room t.sign t.band).fringe)
    (hBready : (A.test idx).InWindow B.threshold z.re)
    (R_cur : TaylorRoom C t.sign t.band (displayedTerms C γ t.sign t.band t.prefixValues))
    (hRdom : (A.test idx).input z ∈ R_cur.domain) (hRlift : R_cur.room.lift = (E idx).lift t.sign t.band)
    {terms : List (TaylorTerm m (t.band.val + 1))}
    (S : TaylorRoom C t.sign ⟨t.band.val + 1, hnext⟩ terms)
    (hSdom : (A.test idx).input z ∈ S.domain)
    (hSlift : S.room.lift = (E idx).lift t.sign ⟨t.band.val + 1, hnext⟩)
    (f : Fin m × Space t.band.val)
    (hf : f ∈ termFactors (displayedTerms C γ t.sign t.band t.prefixValues))
    (hsub : TaylorSeries.FactorsWithin (termFactors terms)
      (BandExpansion.factorSeries (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) f.1 f.2))
    {word : List (ComplexDerivativeSlot (n + k))} (hword : word ∈ R.derivatives) :
    let M_deep := max 0 t.budget + displayedTransitionDepth C γ t
    let K_deep := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
    SubJetBound (fun x => (R_cur.valuation x).factor f -
        TaylorSeries.value (S.valuation x) (R_cur.room.scaleValue t.band x)
          (BandExpansion.factorSeries K_deep f.1 f.2))
      ((A.test idx).input z) word
      (B.constant * Real.exp (-M_deep *
        (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  intro M_deep K_deep u hu
  have huQ : u ∈ Q.derivatives := h_src.2.2.1 (R.derivatives_sublist word hword u hu)
  by_cases hα : f.2 ≠ 0
  · let P := displayedDeepFactorAt C γ scaleCoeff scaleRep h_src A E B t ht f.1 f.2 hα hf
    obtain ⟨s, r, S_loc, hs, hr, hS_loc, hxs, hxr, hxS_loc, _, hest⟩ :=
      backgroundLabelTransition_exists_room_realization f.1 t.sign t.band f.2 M_deep
        B.threshold B.constant P idx hnext ⟨hz, hBready⟩
    have hser : BandExpansion.factorSeries K_deep f.1 f.2 = atlasChildSeries f.1 f.2 P.truncation.terms := by
      unfold BandExpansion.factorSeries atlasChildSeries; dsimp [K_deep, deepChildren]; rw [dite_eq_left hα, dite_eq_left hf]
    let raw := (C.backgroundAtlas f.1).raw t.sign ⟨t.band.castSucc, f.2⟩
    let U := R_cur.domain ∩ S.domain ∩ s.domain ∩ raw.domain r ∩ S_loc.domain
    have hU : IsOpen U :=
      (((R_cur.domain_open.inter S.domain_open).inter s.domain_open).inter (raw.domain_open r)).inter S_loc.domain_open
    have hxU : (A.test idx).input z ∈ U := ⟨⟨⟨⟨hRdom, hSdom⟩, hxs⟩, hxr⟩, hxS_loc⟩
    have hev : (fun x => (R_cur.valuation x).factor f -
        TaylorSeries.value (S.valuation x) (R_cur.room.scaleValue t.band x) (BandExpansion.factorSeries K_deep f.1 f.2)) =ᶠ[𝓝 ((A.test idx).input z)]
        (fun x => raw.value r x - TaylorSeries.value (S_loc.valuation x) (s.scaleValue t.band x) (atlasChildSeries f.1 f.2 P.truncation.terms)) := by
      filter_upwards [hU.mem_nhds hxU] with x hx
      have hfac : (R_cur.valuation x).factor f = raw.value r x := by
        simp only [TaylorRoom.valuation, dite_eq_left hf, TaylorRoom.factorValue]
        exact raw.overlap (R_cur.factor ⟨f, hf⟩) r
          ((R_cur.factor_lift ⟨f, hf⟩).trans (hRlift.trans hr.symm))
          ⟨((R_cur.mem_domain x).mp hx.1.1.1.1).2 ⟨f, hf⟩, hx.1.2⟩
      have hscale : R_cur.room.scaleValue t.band x = s.scaleValue t.band x :=
        CurrentRoom.scaleValue_overlap R_cur.room s (hRlift.trans hs.symm) t.band
          ⟨((R_cur.mem_domain x).mp hx.1.1.1.1).1, hx.1.1.2⟩
      have hval := TaylorRoom.series_value_overlap S S_loc (hSlift.trans hS_loc.symm)
        (hser ▸ hsub) (factorsWithin_atlasChildSeries f.1 f.2 P.truncation.terms)
        hscale ⟨hx.1.1.1.2, hx.2⟩
      rw [hfac, hser, hval]
    rw [(complexIndependentJet_eventuallyEq hev u).self_of_nhds]; exact hest u huQ
  · have h0 : f.2 = 0 := not_not.mp hα
    let P := displayedBackgroundDeepTransition C γ scaleCoeff scaleRep h_src A E B t ht f.1
    obtain ⟨s, S_loc, hs, hS_loc, hxs, hxS_loc, _, hest⟩ :=
      backgroundTransition_exists_room_realization f.1 t.sign t.band M_deep
        B.threshold B.constant P idx hnext ⟨hz, hBready⟩
    have hser : BandExpansion.factorSeries K_deep f.1 f.2 =
        atlasChildSeries f.1 0 P.truncation.terms := by
      unfold BandExpansion.factorSeries atlasChildSeries
      dsimp [K_deep, deepChildren]; rw [dite_eq_right hα, h0]
    let U := R_cur.domain ∩ S.domain ∩ s.domain ∩ S_loc.domain
    have hU : IsOpen U :=
      ((R_cur.domain_open.inter S.domain_open).inter s.domain_open).inter S_loc.domain_open
    have hxU : (A.test idx).input z ∈ U := ⟨⟨⟨hRdom, hSdom⟩, hxs⟩, hxS_loc⟩
    have hf0 : (f.1, (0 : Space t.band.val)) ∈ termFactors (displayedTerms C γ t.sign t.band t.prefixValues) := by
      rcases f with ⟨l, α⟩; dsimp at h0 ⊢; subst h0; exact hf
    have hev : (fun x => (R_cur.valuation x).factor f -
        TaylorSeries.value (S.valuation x) (R_cur.room.scaleValue t.band x)
          (BandExpansion.factorSeries K_deep f.1 f.2)) =ᶠ[𝓝 ((A.test idx).input z)]
        (fun x => (C.background t.sign t.band f.1).value (s.background f.1) x -
          TaylorSeries.value (S_loc.valuation x) (s.scaleValue t.band x)
            (atlasChildSeries f.1 0 P.truncation.terms)) := by
      filter_upwards [hU.mem_nhds hxU] with x hx
      have hfac : (R_cur.valuation x).factor f = (C.background t.sign t.band f.1).value (s.background f.1) x := by
        rw [show f = (f.1, 0) from Prod.ext rfl h0]
        exact factor_zero_eq_background_local R_cur s (hRlift.trans hs.symm) f.1 hf0 hx.1.1.1 hx.1.2
      have hscale : R_cur.room.scaleValue t.band x = s.scaleValue t.band x :=
        CurrentRoom.scaleValue_overlap R_cur.room s (hRlift.trans hs.symm) t.band
          ⟨((R_cur.mem_domain x).mp hx.1.1.1).1, hx.1.2⟩
      have hval := TaylorRoom.series_value_overlap S S_loc (hSlift.trans hS_loc.symm)
        (hser ▸ hsub) (factorsWithin_atlasChildSeries f.1 0 P.truncation.terms)
        hscale ⟨hx.1.1.2, hx.2⟩
      rw [hfac, hser, hval]
    rw [(complexIndependentJet_eventuallyEq hev u).self_of_nhds]; exact hest u huQ

end Hilbert16.ExponentialMonomial
