import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.OfRestrictionSmaller
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.GrowthTransportShape
import Hilbert16.Blueprint.Pending.OrdinaryAnchorProfileTransport
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Background
import Hilbert16.PacketCalculus.Pending.PolyMapShape
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.PacketCalculus.PreparedEvaluation
/-!
# Output bounds of the polynomial packet: anchor production
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- Uniform forward anchor families of the polynomial packet with every
ordinary test in a given affine subspace through the germ, from the base
production on the same subspace.
Source: 04-calculus.tex:245–313,704–794. -/
theorem polyOrdinarySubspaceProduce (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (reads : ∀ i, PreparationReadsWords (evalMap i).prepare)
    (pd : ℕ) (Mc : Fin pd → Fin n → ℝ) (R : PacketRequest m n k b)
    (T : PacketTargets (polyOrdinaryTerminalCore A p) (polyPreparedPlan A evalMap p D R).working)
    (hT : ∀ q, OrdinaryConstraint b Mc (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ I : IndependentAnchorTests T (polyPreparedPlan A evalMap p D R).comparisons,
      Nonempty (OrdinaryAnchorProfileData I) ∧
      (∀ q z, OrdinaryConstraint b Mc ((I.family.test q).ordinary.value z)) ∧
      Nonempty (DifferentiatedPacketBounds I.family I.evaluation) ∧
      Nonempty (UniformAnchorGeometry I) ∧
      I.family.UniformForwardThresholds ∧
      (∀ q (i : Fin m) (u : ℝ), (I.family.test q).geometry.commonStart < u →
        (I.family.test q).path.referenceLog i u ≤
          D.uniform_forward_anchors.rateConstant * (I.family.test q).path.rate i u) ∧
      (∀ L : PacketRequest m n k b, L.GrowthExtension R →
        PacketLabelGrowth I.family I.evaluation L
          (polyGrowthTransport (polySourceTuple A evalMap) p L
            (D.uniform_forward_anchors.growthBound
              ((polyOrdinaryEvaluationMap (polySourceTuple A evalMap) p).prepare L)))) ∧
      ∃ history : ℕ → (polyOrdinaryAvailability A evalMap p D reads).History, ∀ q,
        ((polyOrdinaryAvailability A evalMap p D reads).state (history q)).request =
          (polyPreparedPlan A evalMap p D R).working ∧
        HEq (((polyOrdinaryAvailability A evalMap p D reads).state (history q)).family.test ())
          (I.family.test q) ∧
        (((polyOrdinaryAvailability A evalMap p D reads).state (history q)).evaluation ()).lift =
          (I.evaluation q).lift ∧
        ∀ L : PacketRequest m n k b, L.GrowthExtension R →
          PacketLabelGrowth ((polyOrdinaryAvailability A evalMap p D reads).state (history q)).family
            ((polyOrdinaryAvailability A evalMap p D reads).state (history q)).evaluation L
            (polyGrowthTransport (polySourceTuple A evalMap) p L
            (D.uniform_forward_anchors.growthBound
              ((polyOrdinaryEvaluationMap (polySourceTuple A evalMap) p).prepare L))) := by
    let M := polyOrdinaryFullMap (polySourceTuple A evalMap) p
    let P := (polyOrdinaryCentralOperation A p).restriction
    let S' := polyRaised A evalMap p D R
    let base := polyBaseRequest A evalMap p D R
    let Q := (D.plan base).working
    obtain ⟨I_C, history, ⟨profile⟩, hsub, ⟨B_C⟩, ⟨G_C⟩, hU_C, hrate_C, hgrowth_C, hh⟩ :=
      polyProducedHistories (A := A) (evalMap := evalMap) (p := p) (D := D) R T pd Mc hT
    have hPO' : (M.prepare S').Refines Q := by
      rw [polyRaisedPrep_eq]
      exact (D.plan base).refines
    have hG : PacketLabelGrowth I_C.family I_C.evaluation (M.prepare S')
        (D.uniform_forward_anchors.growthBound (polyPrep A evalMap p D R)) := by
      rw [polyRaisedPrep_eq]
      exact PacketLabelGrowth.raiseSideWeight
        (hgrowth_C _ (polyPrepared_growthExtension_base A evalMap p D R))
    have hprepL : ∀ L : PacketRequest m n k b, L.GrowthExtension R →
        (M.prepare L).GrowthExtension base := by
      intro L hL
      have h := M.prepare_growthExtension L S' (hL.trans (polyRaised_growthExtension R))
      rw [polyRaisedPrep_eq] at h
      exact h
    let covered := (M.boundsOfBase ℕ S' Q hPO' I_C.family I_C.evaluation _ B_C hG
        (PolyHistory.side (history 0) |> fun h => by
          have hr : (history 0).request = polySrc A p D R := (hh 0).1
          rw [hr] at h
          exact h)).choose
    have hOv := PacketRequest.overlay_refines_right ((M.refines S').trans hPO')
    let out := overlayAnchorsOfBounds (S := S') P M hPO' I_C covered
    refine ⟨out,
      ordinaryAnchorProfileData_transport I_C out profile rfl rfl
        (fun q _ _ _ hz => (I_C.family.test q).weaken_domain_subset hOv hz)
        (fun _ => le_rfl) (fun _ => rfl)
        (fun _ => le_rfl) profile.values,
      fun q z hz => hsub q z hz, ⟨covered⟩,
      ⟨G_C.ofSameGeometry
        (fun q => (I_C.family.test q).weaken_commonStart_of_backstep hOv rfl)
        (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (PacketRequest.overlay_refines_right ((M.refines S').trans hPO')).2.2.2.2.2.2.2.2.2.2.1⟩,
      hU_C.weaken (PacketRequest.overlay_refines_right ((M.refines S').trans hPO')) rfl,
      fun q i u hu => hrate_C q i u
        (((I_C.family.test q).commonStart_le_weakenCut (PacketRequest.overlay_refines_right ((M.refines S').trans hPO'))).trans_lt hu),
      fun L hL => M.growthOfBase ℕ S' Q hPO' I_C.family I_C.evaluation L _
        (hL.trans (polyRaised_growthExtension R)) (hgrowth_C _ (hprepL L hL)),
      history, fun q => ⟨?_, ?_, ?_, ?_⟩⟩
    · change (polyDemand A evalMap p D (history q).request).overlay
        (D.availability.state (history q).baseHistory).request = (polySrc A p D R).overlay Q
      rw [(hh q).1, (hh q).2.1]
      rfl
    · exact PacketTest.weaken_heq (hh q).2.1
        (by
          change (polyDemand A evalMap p D (history q).request).overlay
            (D.availability.state (history q).baseHistory).request = (polySrc A p D R).overlay Q
          rw [(hh q).1, (hh q).2.1]
          rfl)
        (hh q).2.2.1
        (PacketRequest.overlay_refines_right ((M.refines _).trans (history q).prep_refines))
        (PacketRequest.overlay_refines_right ((M.refines S').trans hPO'))
    · change (M.evaluateOverlay (history q).prep_refines
          ((D.availability.state (history q).baseHistory).evaluation ())).lift =
        (M.evaluateOverlay hPO' (I_C.evaluation q)).lift
      exact (M.evaluateOverlay_lift (history q).prep_refines _).trans
        ((hh q).2.2.2.1.trans (M.evaluateOverlay_lift hPO' _).symm)
    · intro L hL
      have hS : R.GrowthExtension (polyDemand A evalMap p D (history q).request) := by
        rw [(hh q).1]
        exact polyRaised_growthExtension R
      exact M.growthOfBase Unit _ _ (history q).prep_refines
        (D.availability.state (history q).baseHistory).family
        (D.availability.state (history q).baseHistory).evaluation L _
        (hL.trans hS)
        ((hh q).2.2.2.2 _ (hprepL L hL))

/-- Uniform forward anchor production for the polynomial packet: the base
anchor families at the raised base request, with the transports applied at
the raised control request.
Source: 04-calculus.tex:245–313,704–794. -/
def polyOrdinaryUniformForwardAnchors (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (reads : ∀ i, PreparationReadsWords (evalMap i).prepare) :
    UniformForwardAnchorProduction (polyOrdinaryTerminalCore A p)
      (polyPreparedPlan A evalMap p D) (polyOrdinaryAvailability A evalMap p D reads) where
  targets R := (polyOrdinaryRegime A p D).targets_nonempty _
  growthBound L := polyGrowthTransport (polySourceTuple A evalMap) p L
    (D.uniform_forward_anchors.growthBound
      ((polyOrdinaryEvaluationMap (polySourceTuple A evalMap) p).prepare L))
  growthBound_sameShape := PacketRequest.transport_sameShape
    (polyOrdinaryMap_growthControlInvariant (polySourceTuple A evalMap) p
      fun i => ((polySourceTuple A evalMap).evaluationMap i).growthControlInvariant)
    D.uniform_forward_anchors.growthBound_sameShape
  rateConstant := D.uniform_forward_anchors.rateConstant
  rateConstant_positive := D.uniform_forward_anchors.rateConstant_positive
  certified := D.uniform_forward_anchors.TransportCertificate
    (V' := polyOrdinaryAvailability A evalMap p D reads) PolyHistory.baseHistory
    D.uniform_forward_anchors.rateConstant
    (fun L => polyGrowthTransport (polySourceTuple A evalMap) p L
      (D.uniform_forward_anchors.growthBound
        ((polyOrdinaryEvaluationMap (polySourceTuple A evalMap) p).prepare L)))
  certified_background := PolyForwardFamilies.certified_background reads
  certified_background_later := fun _ S cert Q ext held fit =>
    PolyForwardFamilies.certified_background_later reads S cert Q ext held fit
  certified_growth := fun _ _ h => h.2
  forward_families := poly_forwardFamilies A evalMap p D reads
  produce R T := by
    obtain ⟨I, -, -, h⟩ := polyOrdinarySubspaceProduce A evalMap p D reads 0 Fin.elim0 R T
      (fun _ e => e.elim0)
    exact ⟨I, h⟩
  subspace_produce pd Mc R T hT := polyOrdinarySubspaceProduce A evalMap p D reads pd Mc R T hT
  next_growth h R' hr words L hL := by
    let M := polyOrdinaryFullMap (polySourceTuple A evalMap) p
    let V := D.availability
    let Q := (V.state h.baseHistory).request
    have hr_base := polyNextRequest_laterExtension h R' hr
    have nativeDemands := polyNextPreparedDemands reads h R' words
    have hprep : (M.prepare L).GrowthExtension
        (polyNextRequest (A := A) (evalMap := evalMap) (p := p) (D := D) Q R') :=
      (M.prepare_growthExtension L _ (hL.trans (polyDemand_growthExtension R'))).trans
        (polyDemandPrep_growthExtension_next Q R')
    exact M.growthOfBase Unit _ _ (polyHistoryNext reads h R' hr words).prep_refines
      (V.state (V.next h.baseHistory _ hr_base nativeDemands)).family
      (V.state (V.next h.baseHistory _ hr_base nativeDemands)).evaluation L _
      (hL.trans (polyDemand_growthExtension R'))
      (D.uniform_forward_anchors.next_growth h.baseHistory _ hr_base nativeDemands _ hprep)

end Hilbert16.PacketCalculus
