import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.OfRestrictionSmaller
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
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
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.Pending.OrdinaryAnchorProfileTransport
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.SourceDemand.CanonicalRequests
import Hilbert16.PacketCalculus.SourceDemand.CapSensitivity
import Hilbert16.PacketCalculus.SourceDemand.Pending.CapturedForwardAnchors.Caps
import Hilbert16.PacketCalculus.SourceDemand.Pending.CapturedForwardAnchors.Growth
import Hilbert16.PacketCalculus.SourceDemand.PolynomialAvailability
import Hilbert16.PacketCalculus.SourceDemand.PolynomialGrowth
import Hilbert16.PacketCalculus.SourceDemand.PolynomialPlan
import Hilbert16.PacketCalculus.SourceDemand.PolynomialRequests
/-!
# Anchor production for the captured polynomial plan

The base packet produces the family at the cap-restricted base request.
The polynomial map lifts it at the unit-cap raised demand, and label growth
returns to the original request.
Source: 03-separation.tex:1211–1299,1335–1374; 04-calculus.tex:245–313,704–794.
-/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceDemand

open Hilbert16.Blueprint Set

set_option maxHeartbeats 1600000

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- Uniform forward anchors in an affine ordinary subspace, at the captured plan. -/
theorem polyCapturedSubspaceProduce (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (reads : ∀ i, PreparationReadsWords (evalMap i).prepare)
    (pd : ℕ) (Mc : Fin pd → Fin n → ℝ) (R : PacketRequest m n k b)
    (T : PacketTargets (polyOrdinaryTerminalCore A p)
      (polyCapturedPreparedPlan A evalMap p D R).working)
    (hT : ∀ q, OrdinaryConstraint b Mc (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ I : IndependentAnchorTests T (polyCapturedPreparedPlan A evalMap p D R).comparisons,
      Nonempty (OrdinaryAnchorProfileData I) ∧
      (∀ q z, OrdinaryConstraint b Mc ((I.family.test q).ordinary.value z)) ∧
      Nonempty (DifferentiatedPacketBounds I.family I.evaluation) ∧
      Nonempty (UniformAnchorGeometry I) ∧
      I.family.UniformForwardThresholds ∧
      (∀ q (i : Fin m) (u : ℝ), (I.family.test q).geometry.commonStart < u →
        (I.family.test q).path.referenceLog i u ≤
          D.uniform_forward_anchors.rateConstant * (I.family.test q).path.rate i u) ∧
      (∀ L : PacketRequest m n k b, L.GrowthExtension R →
        PacketLabelGrowth I.family I.evaluation L (polyCapturedGrowthBound A evalMap p D L)) ∧
      ∃ history : ℕ → (polyCapturedAvailability A evalMap p D reads).History, ∀ q,
        ((polyCapturedAvailability A evalMap p D reads).state (history q)).request =
          (polyCapturedPreparedPlan A evalMap p D R).working ∧
        HEq (((polyCapturedAvailability A evalMap p D reads).state (history q)).family.test ())
          (I.family.test q) ∧
        (((polyCapturedAvailability A evalMap p D reads).state (history q)).evaluation ()).lift =
          (I.evaluation q).lift ∧
        ∀ L : PacketRequest m n k b, L.GrowthExtension R →
          PacketLabelGrowth
            ((polyCapturedAvailability A evalMap p D reads).state (history q)).family
            ((polyCapturedAvailability A evalMap p D reads).state (history q)).evaluation L
            (polyCapturedGrowthBound A evalMap p D L) := by
  let U := withUniformCaps R 1 zero_lt_one
  let M := polyOrdinaryFullMap (polySourceTuple A evalMap) p
  let P := (polyOrdinaryCentralOperation A p).restriction
  let Sreq := polyRaised A evalMap p D U
  let base := polyCapturedBaseRequest A evalMap p D R
  let Q := (D.plan base).working
  let prep := polyPrep A evalMap p D U
  let prepActual := restrictCaps prep R.maximumJoinEpsilon R.maximumJoinEpsilon_positive
  obtain ⟨I_C, ⟨profile⟩, hsub, ⟨B_C⟩, ⟨G_C⟩, hU_C, hrate_C, hgrowth_C, history_C, hh⟩ :=
    D.uniform_forward_anchors.subspace_produce pd Mc base
      (T.ofRestrictionSmaller P
        (show (polyCapturedPreparedPlan A evalMap p D R).working.ordinary.smaller ⊆
          Q.ordinary.smaller from Subset.rfl)) hT
  have hExtPrep : prepActual.GrowthExtension base :=
    cap_growthExtension (polyPrepared_growthExtension_base A evalMap p D U)
      R.maximumJoinEpsilon R.maximumJoinEpsilon_positive
  have hKprep : D.uniform_forward_anchors.growthBound prepActual =
      D.uniform_forward_anchors.growthBound prep :=
    D.uniform_forward_anchors.growthBound_sameShape _ _ ⟨rfl, rfl, rfl, rfl⟩
  let history : ℕ → PolyHistory A evalMap p D := fun q =>
    { request := polyDemandCapture A p D R
      zeros := listsFixedZeros_polyControlWorking A p D (withUniformCaps R 1 zero_lt_one)
      baseHistory := history_C q
      prep_refines := by
        rw [(hh q).1, polyDemandPrep_eq]
        exact (cap_refines_self (polyBaseRequest A evalMap p D U) R.maximumJoinEpsilon
          R.maximumJoinEpsilon_positive).trans (D.plan base).refines
      joins_eq := by
        rw [(hh q).1]
        exact (D.availability.initial_joins base).trans
          ((polyOrdinaryEvaluationMap (polySourceTuple A evalMap) p).controlsLoose
            (polyDemandCapture A p D R)).retainedJoins
      growth := by
        rw [polyDemandPrep_eq]
        have hg := (hh q).2.2.2 prepActual hExtPrep
        rw [hKprep] at hg
        exact PacketLabelGrowth.raiseSideWeight
          (PacketLabelGrowth.of_sameShape (L := prep) (L' := prepActual)
            ⟨rfl, rfl, rfl, rfl⟩ hg) }
  have hPO : (M.prepare Sreq).Refines Q := by
    rw [polyRaisedPrep_eq]
    exact (cap_refines_self (polyBaseRequest A evalMap p D U) R.maximumJoinEpsilon
      R.maximumJoinEpsilon_positive).trans (D.plan base).refines
  have hGbounds : PacketLabelGrowth I_C.family I_C.evaluation (M.prepare Sreq)
      (D.uniform_forward_anchors.growthBound prep) := by
    rw [polyRaisedPrep_eq]
    have hg := hgrowth_C _ hExtPrep
    rw [hKprep] at hg
    exact PacketLabelGrowth.raiseSideWeight
      (PacketLabelGrowth.of_sameShape (L := prep) (L' := prepActual) ⟨rfl, rfl, rfl, rfl⟩ hg)
  let I := IndependentAnchorTests.ofOverlayLooseMap (S := Sreq) P M hPO I_C M.coverage
  have hweak := PacketRequest.overlay_refines_right ((M.refines Sreq).trans hPO)
  refine ⟨I,
    ordinaryAnchorProfileData_transport I_C I profile rfl rfl
      (fun q _ _ _ hz => (I_C.family.test q).weaken_domain_subset hweak hz)
      (fun _ => le_rfl) (fun _ => rfl) (fun _ => le_rfl) profile.values,
    fun q z hz => hsub q z hz,
    ⟨(M.boundsOfBase ℕ Sreq Q hPO I_C.family I_C.evaluation _
      B_C hGbounds (by
        have hs := PolyHistory.side (history 0)
        have hr : (history 0).request = polyDemandCapture A p D R := rfl
        rw [hr] at hs
        exact hs)).choose⟩,
    ⟨UniformAnchorGeometry.ofOverlayLooseMap (S := Sreq) P M hPO G_C M.coverage⟩,
    hU_C.weaken hweak rfl,
    fun q i u hu => hrate_C q i u (((I_C.family.test q).commonStart_le_weakenCut hweak).trans_lt hu),
    fun L hL => capturedOverlayGrowth A evalMap p D R hPO hgrowth_C L hL,
    history, fun q => ⟨?_, ?_, ?_, ?_⟩⟩
  · change (polyDemand A evalMap p D (history q).request).overlay
      (D.availability.state (history q).baseHistory).request =
        (polyCapturedPreparedPlan A evalMap p D R).working
    rw [show (history q).request = polyDemandCapture A p D R from rfl, (hh q).1]
    rfl
  · exact PacketTest.weaken_heq (hh q).1
      (by
        change (polyDemand A evalMap p D (history q).request).overlay
          (D.availability.state (history q).baseHistory).request =
            (polyCapturedPreparedPlan A evalMap p D R).working
        rw [show (history q).request = polyDemandCapture A p D R from rfl, (hh q).1]
        rfl)
      (hh q).2.1
      (PacketRequest.overlay_refines_right ((M.refines _).trans (history q).prep_refines))
      (PacketRequest.overlay_refines_right ((M.refines Sreq).trans hPO))
  · change (M.evaluateOverlay (history q).prep_refines
        ((D.availability.state (history q).baseHistory).evaluation ())).lift =
      (M.evaluateOverlay hPO (I_C.evaluation q)).lift
    exact (M.evaluateOverlay_lift (history q).prep_refines _).trans
      ((hh q).2.2.1.trans (M.evaluateOverlay_lift hPO _).symm)
  · intro L hL
    exact capturedOverlayGrowth A evalMap p D R (history q).prep_refines
      (fun L₀ hL₀ => (hh q).2.2.2 L₀ hL₀) L hL

/-- Label growth on the state reached by a later request. -/
theorem polyCapturedNextGrowth (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (reads : ∀ i, PreparationReadsWords (evalMap i).prepare)
    (h : (polyCapturedAvailability A evalMap p D reads).History) (R' : PacketRequest m n k b)
    (hr : LaterRequestExtension
      ((polyCapturedAvailability A evalMap p D reads).state h).request R')
    (kept : HeldDemandsKept ((polyCapturedAvailability A evalMap p D reads).state h).request R')
    (L : PacketRequest m n k b) (hL : L.GrowthExtension R') :
    PacketLabelGrowth
      ((polyCapturedAvailability A evalMap p D reads).state
        ((polyCapturedAvailability A evalMap p D reads).next h R' hr kept)).family
      ((polyCapturedAvailability A evalMap p D reads).state
        ((polyCapturedAvailability A evalMap p D reads).next h R' hr kept)).evaluation
      L (polyCapturedGrowthBound A evalMap p D L) := by
  let M := polyOrdinaryFullMap (polySourceTuple A evalMap) p
  let V := D.availability
  let Q := (V.state h.baseHistory).request
  have hr_base := polyNextRequest_laterExtension h R' hr
  have nativeDemands := polyNextPreparedDemands reads h R' kept
  have hprep : (M.prepare L).GrowthExtension
      (polyNextRequest (A := A) (evalMap := evalMap) (p := p) (D := D) Q R') :=
    (M.prepare_growthExtension L _ (hL.trans (polyDemand_growthExtension R'))).trans
      (polyDemandPrep_growthExtension_next Q R')
  exact M.growthOfBase Unit _ _ (polyHistoryNext reads h R' hr kept).prep_refines
    (V.state (V.next h.baseHistory _ hr_base nativeDemands)).family
    (V.state (V.next h.baseHistory _ hr_base nativeDemands)).evaluation L _
    (hL.trans (polyDemand_growthExtension R'))
    (D.uniform_forward_anchors.next_growth h.baseHistory _ hr_base nativeDemands _ hprep)

end Hilbert16.PacketCalculus.SourceDemand
