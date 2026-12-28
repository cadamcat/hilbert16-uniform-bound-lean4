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
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.GrowthTransportShape
import Hilbert16.Blueprint.Pending.OrdinaryAnchorProfileTransport
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlan
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
import Hilbert16.ExponentialMonomial.DisplayedRegime
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialAvailability
import Hilbert16.ExponentialMonomial.Pending.DisplayedFactorDemandShape
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.Pending.MonomialFactorNextGrowth
import Hilbert16.ExponentialMonomial.Pending.MonomialFactorSubspaceProduce
import Hilbert16.ExponentialMonomial.Pending.MonomialForwardFamilies
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.GrowthTransfer
/-!
# Output bounds of the displayed monomial
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Uniform forward anchor families of the displayed monomial with every
ordinary test in a given affine subspace through the germ, transported from
the base production on the same subspace.
Source: 04-calculus.tex:288–354,704–794. -/
theorem monomialSubspaceProduce (C : PacketCore Tag F n b)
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
          (D.uniform_forward_anchors.growthBound (displayedSourceRequest F C γ scaleCoeff scaleRep L)))) ∧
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
                (displayedSourceRequest F C γ scaleCoeff scaleRep L))) := by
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
      fun L hL => displayedLabelGrowth_ofBase F C γ scaleCoeff scaleRep h_src ℕ I_C.family
        I_C.evaluation _ L hL
        (hgrowth_C _ ((displayedSourceRequest_growthExtension F C γ scaleCoeff scaleRep hL).trans hext)),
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
      exact displayedLabelGrowth_ofBase F C γ scaleCoeff scaleRep (history q).source_refines Unit
        (D.availability.state (history q).baseHistory).family
        (D.availability.state (history q).baseHistory).evaluation _ L (hreq ▸ hL)
        ((hh q).2.2.2.2 _ ((displayedSourceRequest_growthExtension F C γ scaleCoeff scaleRep hL).trans
          hext))

/-- Uniform forward anchor production for the displayed monomial packet,
transported from `D.uniform_forward_anchors` at the raised base request.
Source: 04-calculus.tex:288–354,704–794. -/
def monomialUniformForwardAnchors (C : PacketCore Tag F n b)
    (D : PacketData C) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    UniformForwardAnchorProduction (displayedCore F C γ scaleCoeff scaleRep)
      (displayedPlan F C γ scaleCoeff scaleRep D)
      (monomialAvailability C D γ scaleCoeff scaleRep) where
  targets R :=
    (displayedRegime F C γ scaleCoeff scaleRep D.regime).targets_nonempty
      ((displayedPlan F C γ scaleCoeff scaleRep D) R).working
  growthBound L := displayedGrowthTransport F C γ scaleCoeff L
    (D.uniform_forward_anchors.growthBound (displayedFactorDemand C γ L))
  growthBound_sameShape := PacketRequest.transport_sameShape
    (displayedFactorDemand_growthControlInvariant F C γ scaleCoeff)
    D.uniform_forward_anchors.growthBound_sameShape
  rateConstant := D.uniform_forward_anchors.rateConstant
  rateConstant_positive := D.uniform_forward_anchors.rateConstant_positive
  certified := D.uniform_forward_anchors.TransportCertificate
    (V' := monomialAvailability C D γ scaleCoeff scaleRep) DisplayedHistory.baseHistory
    D.uniform_forward_anchors.rateConstant
    (fun L => displayedGrowthTransport F C γ scaleCoeff L
      (D.uniform_forward_anchors.growthBound
        (displayedFactorDemand C γ L)))
  certified_growth := fun _ _ h => h.2
  certified_background := fun _ _ certified =>
    monomial_certifiedBackground C D γ scaleCoeff scaleRep certified
  certified_background_later := fun _ _ certified _ later held fit =>
    monomial_certifiedBackground_later C D γ scaleCoeff scaleRep certified later held fit
  forward_families := monomial_forwardFamilies C D γ scaleCoeff scaleRep
  produce R T := by
    obtain ⟨I, -, -, h⟩ := monomialSubspaceProduce_factorDemand C D γ scaleCoeff scaleRep 0 Fin.elim0 R T
      (fun _ e => e.elim0)
    exact ⟨I, h⟩
  subspace_produce p M R T hT := monomialSubspaceProduce_factorDemand C D γ scaleCoeff scaleRep p M R T hT
  next_growth := monomialHistoryNextGrowth_factorDemand C D γ scaleCoeff scaleRep

end Hilbert16.ExponentialMonomial
