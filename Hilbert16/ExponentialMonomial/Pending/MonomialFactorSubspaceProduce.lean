import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryAnchorProfileTransport
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlan
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialAvailability
import Hilbert16.ExponentialMonomial.Pending.DisplayedFactorDemandSourceGrowth
import Hilbert16.ExponentialMonomial.Pending.DisplayedFactorLabelGrowth
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesLeft
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Subspace anchor production at the fixed factor demand -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Use `displayedProducedHistories` and the displayed independent anchor
tests, as in the original monomial subspace production. For a growth extension
of the caller, its factor demand is a growth extension of the raised base
request: its labels are caller labels, and its added factors are already uses
of that caller's source. Read the base production at that demand and its own
constant, and use `displayedLabelGrowth_ofFactorDemand` with label inclusion from
this caller's growth extension and the reached merge refinement. The histories, side
payment and all other output certificates are unchanged.
Source: 04-calculus.tex:288–354,704–794. -/
theorem monomialSubspaceProduce_factorDemand (C : PacketCore Tag F n b)
    (D : PacketData C) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (p : ℕ) (M : Fin p → Fin n → ℝ) (R : PacketRequest m n k b)
    (T : PacketTargets (displayedCore F C γ scaleCoeff scaleRep)
      ((displayedPlan F C γ scaleCoeff scaleRep D) R).working)
    (hT : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ I : IndependentAnchorTests T ((displayedPlan F C γ scaleCoeff scaleRep D) R).comparisons,
      Nonempty (OrdinaryAnchorProfileData I) ∧
      (∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z)) ∧
      Nonempty (DifferentiatedPacketBounds I.family I.evaluation) ∧
      Nonempty (UniformAnchorGeometry I) ∧
      I.family.UniformForwardThresholds ∧
      (∀ q (i : Fin m) (u : ℝ), (I.family.test q).geometry.commonStart < u →
        (I.family.test q).path.referenceLog i u ≤
          D.uniform_forward_anchors.rateConstant * (I.family.test q).path.rate i u) ∧
      (∀ L : PacketRequest m n k b, L.GrowthExtension R →
        PacketLabelGrowth I.family I.evaluation L (displayedGrowthTransport F C γ scaleCoeff L
          (D.uniform_forward_anchors.growthBound (displayedFactorDemand C γ L)))) ∧
      ∃ history : ℕ → (monomialAvailability C D γ scaleCoeff scaleRep).History, ∀ q,
        ((monomialAvailability C D γ scaleCoeff scaleRep).state (history q)).request =
          ((displayedPlan F C γ scaleCoeff scaleRep D) R).working ∧
        HEq (((monomialAvailability C D γ scaleCoeff scaleRep).state (history q)).family.test ())
          (I.family.test q) ∧
        (((monomialAvailability C D γ scaleCoeff scaleRep).state (history q)).evaluation ()).lift =
          (I.evaluation q).lift ∧
        ∀ L : PacketRequest m n k b, L.GrowthExtension R →
          PacketLabelGrowth ((monomialAvailability C D γ scaleCoeff scaleRep).state (history q)).family
            ((monomialAvailability C D γ scaleCoeff scaleRep).state (history q)).evaluation L
            (displayedGrowthTransport F C γ scaleCoeff L
              (D.uniform_forward_anchors.growthBound
                (displayedFactorDemand C γ L))) := by
  let R_src := displayedBaseRequest F C γ scaleCoeff scaleRep D R
  have hext := displayedSourceRequest_growthExtension_base F C γ scaleCoeff scaleRep D R
  have h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines (D.plan R_src).working :=
    hext.refines.trans (D.plan R_src).refines
  obtain ⟨I_C, history, ⟨profile⟩, hsub, ⟨B_C⟩, ⟨G_C⟩, hU_C, hrate_C, hgrowth_C, hh⟩ :=
    displayedProducedHistories C D γ scaleCoeff scaleRep R T p M hT
  let I := displayedIndependentAnchorTestsOfBase F C D γ scaleCoeff scaleRep R T I_C
  have hside : displayedSideNeed F C γ scaleCoeff R
      (D.uniform_forward_anchors.growthBound (displayedSourceRequest F C γ scaleCoeff scaleRep R)) ≤
        (D.plan R_src).working.minimumSideWeight :=
    (displayedSideNeed_le_base F C γ scaleCoeff scaleRep D R).trans (D.plan R_src).refines.2.2.2.2.1
  have hDemand : ∀ {L : PacketRequest m n k b}, L.GrowthExtension R →
      (displayedFactorDemand C γ L).GrowthExtension R_src := by
    intro L hL
    exact (displayedFactorDemand_growthExtension_source F C γ scaleCoeff scaleRep L).trans
      ((displayedSourceRequest_growthExtension F C γ scaleCoeff scaleRep hL).trans hext)
  refine ⟨I,
    ordinaryAnchorProfileData_transport I_C I profile rfl rfl
      (fun q _ _ _ hz => (I_C.family.test q).weaken_domain_subset
        (displayedPlan_refines_base F C γ scaleCoeff scaleRep D R) hz) (fun _ => le_rfl) (fun _ => rfl)
      (fun _ => le_rfl) profile.values,
    fun q z hz => hsub q z hz,
    ⟨(displayedDifferentiatedBounds_exists C γ scaleCoeff scaleRep
      h_src ℕ I_C.family I_C.evaluation B_C _
      (hgrowth_C _ hext) hside).choose⟩,
    ⟨G_C.ofSameGeometry
      (fun q => (I_C.family.test q).weaken_commonStart_of_backstep
        (displayedPlan_refines_base F C γ scaleCoeff scaleRep D R) rfl)
      (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (displayedPlan_refines_base F C γ scaleCoeff scaleRep D R).2.2.2.2.2.2.2.2.2.2.1⟩,
    hU_C.weaken (displayedPlan_refines_base F C γ scaleCoeff scaleRep D R) rfl,
    fun q i u hu => hrate_C q i u
      (((I_C.family.test q).commonStart_le_weakenCut (displayedPlan_refines_base F C γ scaleCoeff scaleRep D R)).trans_lt hu),
    fun L hL => displayedLabelGrowth_ofFactorDemand F C γ scaleCoeff scaleRep h_src ℕ I_C.family
      I_C.evaluation _ L
      (hL.refines.1.trans (displayedMergeRequest_refines_left F C γ scaleCoeff scaleRep
        R (D.plan R_src).working h_src).1)
      (hgrowth_C _ (hDemand hL)),
    history, fun q => ⟨?_, ?_, (hh q).2.2.2.1, ?_⟩⟩
  · change displayedMergeRequest F C γ scaleCoeff scaleRep (history q).request
      (D.availability.state (history q).baseHistory).request = _
    rw [(hh q).1, (hh q).2.1]
    rfl
  · exact packetTest_weaken_heq (hh q).2.1
      (by
        change displayedMergeRequest F C γ scaleCoeff scaleRep (history q).request
          (D.availability.state (history q).baseHistory).request = _
        rw [(hh q).1, (hh q).2.1]
        rfl)
      (hh q).2.2.1
      (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep
        (history q).request (D.availability.state (history q).baseHistory).request
        (history q).source_refines)
      (displayedPlan_refines_base F C γ scaleCoeff scaleRep D R)
  · intro L hL
    have hreq : (history q).request = R := (hh q).1
    have hLreq : L.GrowthExtension (history q).request := hreq ▸ hL
    exact displayedLabelGrowth_ofFactorDemand F C γ scaleCoeff scaleRep (history q).source_refines Unit
      (D.availability.state (history q).baseHistory).family
      (D.availability.state (history q).baseHistory).evaluation _ L
      (hLreq.refines.1.trans
        (displayedMergeRequest_refines_left F C γ scaleCoeff scaleRep (history q).request
          (D.availability.state (history q).baseHistory).request (history q).source_refines).1)
      ((hh q).2.2.2.2 _ (hDemand hL))

#print axioms monomialSubspaceProduce_factorDemand

end Hilbert16.ExponentialMonomial
