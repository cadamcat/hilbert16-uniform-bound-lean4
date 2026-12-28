import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Displayed label growth from its fixed factor demand -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The factor list pays for every actual read, including the zero prefixes
and a label requested only through a use. A common threshold suffices for
the displayed family. This applies both to the fixed list itself and to
the larger source preparation.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,288–306,315–354. -/
theorem displayedLabelGrowth_of_reads
    (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    (ι : Type) (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (K : ℝ) (L : PacketRequest m n k b)
    {M : PacketRequest m n k b}
    (reads : (displayedFactorDemand C γ L).GrowthDemandRefines M)
    (hG : PacketLabelGrowth A_base E_base M K) :
    PacketLabelGrowth
      (A_base.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src) rfl)
      (fun i => displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i)) L
      (displayedGrowthTransport F C γ scaleCoeff L K) := by
  have hWQ := displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src
  obtain ⟨H_G, hH_G, g⟩ := hG
  set D := displayedRequestConst F C γ (displayedFactorKeys L.labels L.domainUses).toFinset L.derivatives with hD
  have hD0 : 0 ≤ D := displayedRequestConst_nonneg F C γ _ _
  have hK := abs_nonneg K
  have hT : (|K| + 3) * D ≤ displayedGrowthTransport F C γ scaleCoeff L K := by
    unfold displayedGrowthTransport; linarith
  have hKT : K ≤ displayedGrowthTransport F C γ scaleCoeff L K := by
    unfold displayedGrowthTransport
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ |K| + 3) hD0
    linarith [le_abs_self K]
  let H : RateThreshold m := ⟨H_G.comparisons ++ (displayedGrowthThreshold A_base).comparisons⟩
  have rG : ∀ {P : FreePath F} {u : ℝ}, H.Ready P u → H_G.Ready P u :=
    fun h e he => h e (List.mem_append_left _ he)
  have rD : ∀ {P : FreePath F} {u : ℝ}, H.Ready P u → (displayedGrowthThreshold A_base).Ready P u :=
    fun h e he => h e (List.mem_append_right _ he)
  have hsub : ∀ {w}, w ∈ L.derivatives → ∀ v, v.Sublist w → v ∈ M.derivatives :=
    fun hw v hv => reads.2.2 (L.derivatives_sublist _ hw v hv)
  have old : ∀ u ∈ L.domainUses, u ∈ M.domainUses :=
    fun u hu => reads.2.1 u (List.mem_append_left _ hu)
  have hreq : ∀ {sign j α l}, RequestedBackgroundLabel L sign j α l →
      RequestedBackgroundLabel M sign j α l := by
    rintro sign j α l ⟨u, hu, hs, hbn, hlab⟩
    exact ⟨u, old u hu, hs, hbn, hlab⟩
  have inherited {i : ι} {sign : Bool} {j : Fin m} {α : Space j.val} {l : Fin m} {z : ℂ}
      (h : ((A_base.test i).weaken hWQ).BackgroundDemandAt L l sign ⟨Fin.castSucc j, α⟩ z) :
      (A_base.test i).BackgroundDemandAt M l sign ⟨j.castSucc, α⟩ z := by
    obtain ⟨u, hu, hs, hb, he, ho, hz⟩ := h
    exact ⟨u, old u hu, hs, hb, he, ho,
      (A_base.test i).ownerRegion_weaken_subset hWQ _ _ _ hz⟩
  have factorAt {i : ι} {sign : Bool} {j : Fin m} {α β : Space j.val}
      {l : Fin m} {z : ℂ}
      (main : ((A_base.test i).weaken hWQ).MainDemandAt L sign ⟨j.castSucc, α⟩ z)
      (factor : PacketDomainUse.mk sign ⟨j.castSucc, β⟩ (some l) j .band ∈
        taylorFactorUses C γ (sign, ⟨j.castSucc, α⟩)) :
      RequestedBackgroundLabel M sign j β l ∧
        (A_base.test i).BackgroundDemandAt M l sign ⟨j.castSucc, β⟩ z := by
    have read : (A_base.test i).BackgroundDemandAt M l sign ⟨j.castSucc, β⟩ z := by
      refine displayedFactor_of_demand F C γ ?_ ?_ (PacketTest.mainDemandAt_mono
        ((A_base.test i).ownerRegion_weaken_subset hWQ) main) factor
      · intro key listed u used
        exact reads.2.1 u (List.mem_append_right _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨key, Finset.mem_toList.mpr listed, used⟩)))
      · intro v requested u used
        exact reads.2.1 u (List.mem_append_right _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨v, requested, used⟩)))
    refine ⟨?_, read⟩
    obtain ⟨v, mem, side, background, label, own, _⟩ := read
    exact ⟨v, mem, side, background, label, own⟩
  have fac {sign : Bool} {j : Fin m} {α : Space j.val} {f : Fin m × Space j.val}
      (hf : f ∈ termFactors (displayedTerms C γ sign j α)) :
      PacketDomainUse.mk sign ⟨j.castSucc, f.2⟩ (some f.1) j .band ∈
        taylorFactorUses C γ (sign, ⟨j.castSucc, α⟩) := by
    unfold taylorFactorUses
    rw [dite_eq_left (show j.castSucc.val < m from j.isLt)]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨f, Finset.mem_toList.mpr
      (mem_termFactors_labelTerms hf), rfl⟩)
  have background {sign : Bool} {j : Fin m} {α : Space j.val} (l : Fin m) :
      PacketDomainUse.mk sign ⟨j.castSucc, 0⟩ (some l) j .band ∈
        taylorFactorUses C γ (sign, ⟨j.castSucc, α⟩) := by
    unfold taylorFactorUses
    rw [dite_eq_left (show j.castSucc.val < m from j.isLt)]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩)
  refine ⟨H, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hH_G e he
    · exact displayedGrowthThreshold_expressions A_base e he
  · intro i sign j α w hw z inc
    have hz : z ∈ ((A_base.test i).geometry.room sign j).belowSide :=
      (A_base.test i).ownerRegion_weaken_subset hWQ sign j .band inc.1.1
    have hr : H.Ready (A_base.test i).path z.re := inc.1.2.2
    have hα : L.RequestedMainLabel sign ⟨j.castSucc, α⟩ := inc.2.requestedMainLabel
    have hent := (A_base.test i).path.enteringExceptional_nonnegative j
    have hS := (A_base.test i).geometry.scale_re_positive le_rfl hz.1
    have hone := (displayedGrowth_point A_base i hz (rD hr)).1
    set S := (((A_base.test i).geometry.determination sign j).scale j z).re
    have hG0 : 0 ≤ |K| * (S + (A_base.test i).path.enteringExceptional j) := by positivity
    have hb := displayedRaw_logPlusNorm_le F C γ scaleCoeff scaleRep h_src A_base E_base i sign j α
      w hz (rD hr) hG0
      (fun f hf v hv => by
        refine (g.background_raw_growth i sign j f.2 f.1
          (factorAt inc.2 (fac hf)).1 v (hsub hw v hv)
          z hz ⟨inc.1.2.1, rG hr⟩
          (factorAt inc.2 (fac hf)).2).trans ?_
        nlinarith [le_abs_self K])
      (fun l v hv => by
        refine (g.background_raw_growth i sign j 0 l
          (factorAt inc.2 (background l)).1 v (hsub hw v hv)
          z hz ⟨inc.1.2.1, rG hr⟩
          (factorAt inc.2 (background l)).2).trans ?_
        nlinarith [le_abs_self K])
    have ha := displayedTermConst_le_request F C γ
      (List.mem_toFinset.mpr (mem_displayedFactorKeys hα)) hw
    have ha0 := displayedTermConst_nonneg F C γ sign j α w.length
    refine hb.trans ?_
    calc displayedTermConst F C γ sign j α w.length *
          (|K| * (S + (A_base.test i).path.enteringExceptional j) + S + 1)
        ≤ D * ((|K| + 3) * (S + (A_base.test i).path.enteringExceptional j)) := by
          refine mul_le_mul ha (by nlinarith) (by positivity) hD0
      _ = ((|K| + 3) * D) * S + ((|K| + 3) * D) * (A_base.test i).path.enteringExceptional j := by
          ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hT hS.le) (mul_le_mul_of_nonneg_right hT hent)
  · intro i sign j α w hw z inc use
    have hz : z ∈ ((A_base.test i).geometry.room sign j).fringe :=
      (A_base.test i).weaken_fringe_subset hWQ inc.1
    have hr : H.Ready (A_base.test i).path z.re := inc.2.2
    have hα := use.requestedMainLabel
    have hzb := BandRoom.fringe_subset_belowSide _ hz
    have hS := (A_base.test i).geometry.scale_re_positive le_rfl hz.1
    have hone := (displayedGrowth_point A_base i hzb (rD hr)).1
    set S := (((A_base.test i).geometry.determination sign j).scale j z).re
    have hG0 : 0 ≤ |K| * S := by positivity
    have hb := displayedRaw_logPlusNorm_le F C γ scaleCoeff scaleRep h_src A_base E_base i sign j α
      w hzb (rD hr) hG0
      (fun f hf v hv => by
        refine (g.background_raw_side i sign j f.2 f.1
          (factorAt use (fac hf)).1 v (hsub hw v hv)
          z hz ⟨inc.2.1, rG hr⟩
          (factorAt use (fac hf)).2).trans ?_
        nlinarith [le_abs_self K])
      (fun l v hv => by
        refine (g.background_raw_side i sign j 0 l
          (factorAt use (background l)).1 v (hsub hw v hv)
          z hz ⟨inc.2.1, rG hr⟩
          (factorAt use (background l)).2).trans ?_
        nlinarith [le_abs_self K])
    have ha := displayedTermConst_le_request F C γ
      (List.mem_toFinset.mpr (mem_displayedFactorKeys hα)) hw
    have ha0 := displayedTermConst_nonneg F C γ sign j α w.length
    refine hb.trans ?_
    calc displayedTermConst F C γ sign j α w.length * (|K| * S + S + 1)
        ≤ D * ((|K| + 3) * S) := mul_le_mul ha (by nlinarith) (by positivity) hD0
      _ = ((|K| + 3) * D) * S := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hT hS.le
  · intro i sign j α l hα w hw z hz hr use
    have hz : z ∈ ((A_base.test i).geometry.room sign j).belowSide :=
      (A_base.test i).ownerRegion_weaken_subset hWQ sign j .band hz
    have hS := (A_base.test i).geometry.scale_re_positive le_rfl hz.1
    have hent := (A_base.test i).path.enteringExceptional_nonnegative j
    exact (g.background_raw_growth i sign j α l (hreq hα) w (reads.2.2 hw) z hz
      ⟨hr.1, rG hr.2⟩ (inherited use)).trans
      (add_le_add (mul_le_mul_of_nonneg_right hKT hS.le) (mul_le_mul_of_nonneg_right hKT hent))
  · intro i sign j α l hα w hw z hz hr use
    have hz : z ∈ ((A_base.test i).geometry.room sign j).fringe :=
      (A_base.test i).ownerRegion_weaken_subset hWQ sign j .fringe hz
    have hS := (A_base.test i).geometry.scale_re_positive le_rfl hz.1
    exact (g.background_raw_side i sign j α l (hreq hα) w (reads.2.2 hw) z hz
      ⟨hr.1, rG hr.2⟩ (inherited use)).trans
      (mul_le_mul_of_nonneg_right hKT hS.le)

end Hilbert16.ExponentialMonomial
