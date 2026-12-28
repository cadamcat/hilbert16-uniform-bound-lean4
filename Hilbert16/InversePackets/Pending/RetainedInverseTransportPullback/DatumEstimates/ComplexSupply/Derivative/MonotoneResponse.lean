import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.Pending.DerivPlannedEstimates
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.ForwardResponse
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneNextRequest
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotonePlan
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneResponseInput
import Hilbert16.PacketCalculus.PolyAssemblyBase
/-! # Derivative responses with their full source evaluations

The derivative response is evaluated from the selected response of the
original datum. The full original tests and evaluations are retained before
the forward evaluation is applied.
Source: 03-separation.tex:78–112; 04-calculus.tex:95–127,223–241,356–402.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

private theorem derivativeMonotoneForward_firstBand (K : DerivativeConstruction C S slot) :
    K.core.firstBand = C.firstBand :=
  Fin.ext (by rw [K.core.firstBand_zero, C.firstBand_zero])

private theorem derivativeMonotoneForward_cast_symm_cast {α β : Sort _} (h : α = β) (a : α) :
    cast h.symm (cast h a) = a := by
  cases h
  rfl

/-- Preparation of the raised source demand is exactly the paying request. -/
theorem derivativeMonotoneForward_prepare (D : PacketData C) (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) :
    K.evaluationMap.prepare (derivativeMonotoneRaised D K R) = derivativeMonotoneBaseRequest D K R :=
  K.evaluationMap.prepare_raiseSideWeight _ _

/-- The full selected source response can be evaluated at the derivative demand. -/
theorem derivativeMonotoneForward_refines (D : PacketData C) (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) :
    (K.evaluationMap.prepare (derivativeMonotoneRaised D K R)).Refines
      (D.plan (derivativeMonotoneBaseRequest D K R)).working := by
  rw [derivativeMonotoneForward_prepare]
  exact (D.plan _).refines

/-- Evaluate the actual original response along the derivative map, preserving
its ordinary function, total real reference, domains and angular geometry.
The selected evaluation preserves coverage at the original seed points,
03-separation.tex:91–147 and 04-calculus.tex:95–109,356–402. -/
def derivativeMonotoneForwardResponse (D : PacketData C) (K : DerivativeConstruction C S slot)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn)
    (hcut : DerivativeCutoffSources K)
    (select : DerivBoundsSelection K) :
    ∀ (R : PacketRequest m n k b) (ι : Type)
      (A : ControlledPacketTests F b (derivativeMonotonePlan D K R).working ι),
      A.Covers (derivativeMonotonePlan D K R).comparisons → derivativeMonotoneFamilyRooms D K R ι A →
      ∀ E : ∀ i, PacketFlagEvaluation K.core (A.test i), FlagPacketResponse A E :=
  fun R ι A h hr E => by
    classical
    let M := K.evaluationMap
    let W : PacketRequest m n k b := (derivativeMonotoneControlPlan K R).working
    let κ : ℝ := D.uniform_forward_anchors.growthBound (M.prepare W)
    let R'' : PacketRequest m n k b := W.raiseSideWeight (M.sideNeed W κ)
    let base : PacketRequest m n k b := derivativeMonotoneBaseRequest D K R
    have hPrep : M.prepare R'' = base := by
      show M.prepare (W.raiseSideWeight (M.sideNeed W κ)) =
        (M.prepare W).raiseSideWeight (M.sideNeed W κ)
      exact M.prepare_raiseSideWeight W (M.sideNeed W κ)
    let Q : PacketRequest m n k b := (D.plan base).working
    have hPO : (M.prepare R'').Refines Q := hPrep.symm ▸ (D.plan base).refines
    let A₀ : ControlledPacketTests F b Q ι := derivativeMonotoneBaseFamily D K R A
    have h₀ : A₀.Covers (D.plan base).comparisons := h
    let E₀ : ∀ i, PacketFlagEvaluation C (A₀.test i) :=
      derivativeMonotoneBaseEvaluation D K R A E
    let Rsp : FlagPacketResponse A₀ E₀ := D.planned_response base ι A₀ h₀ hr E₀
    have hWQ : (R''.overlay Q).Refines Q :=
      PacketRequest.overlay_refines_right ((M.refines R'').trans hPO)
    have hWR : W.GrowthExtension R'' :=
      PacketRequest.growthExtension_raiseSideWeight W (M.sideNeed W κ)
    have hprepW : (M.prepare W).GrowthExtension base := by
      have h := M.prepare_growthExtension W R'' hWR
      rwa [hPrep] at h
    have hG : PacketLabelGrowth Rsp.family Rsp.evaluation (M.prepare R'') κ := by
      rw [hPrep]
      exact PacketLabelGrowth.raiseSideWeight
        (D.planned_growth base ι A₀ h₀ hr E₀ (M.prepare W) hprepW)
    have hside : M.sideNeed R'' κ ≤ R''.minimumSideWeight := by
      change M.sideNeed (W.raiseSideWeight (M.sideNeed W κ)) κ ≤
        (W.raiseSideWeight (M.sideNeed W κ)).minimumSideWeight
      rw [M.sideNeed_raiseSideWeight]
      exact le_max_right _ _
    let B' : DifferentiatedPacketBounds (Rsp.family.weaken hWQ rfl)
        (fun i => M.evaluateOverlay hPO (Rsp.evaluation i)) :=
      select ι R'' Q hPO Rsp.family Rsp.evaluation κ Rsp.bounds hG hside
    exact
      { family := Rsp.family.weaken hWQ rfl
        evaluation := fun i => M.evaluateOverlay hPO (Rsp.evaluation i)
        bounds := B'
        same_inputs := fun i => Rsp.same_inputs i
        domain_subset := fun i sign j _ hz => Rsp.domain_subset i sign j
          ((Rsp.family.test i).weaken_domain_subset hWQ hz)
        side_weight := fun i => Rsp.side_weight i
        side_power := fun i => Rsp.side_power i
        epsilon := fun i j => Rsp.epsilon i j
        contours := fun i sign j u hu hu' => Rsp.contours i sign j u
          (by rw [(Rsp.family.test i).geometry.common_start]; exact
            ((Rsp.family.test i).commonStart_le_weakenCut hWQ).trans_lt hu) hu'
        side_defining := fun i sign j z hz => Rsp.side_defining i sign j z
          ((Rsp.family.test i).weaken_domain_subset hWQ hz)
        cutoff_overlap := fun i c word z hz hz' => by
          have agree := K.cutoffJets_of_lifts hcut R'' _ hPO (Rsp.family.test i) (Rsp.evaluation i) c
          have hz1 : z ∈ (Rsp.evaluation i).cutoffDomain (cast K.cutoffType c) := by
            have h0 : z ∈ (M.evaluateOn R'' _ hPO (Rsp.family.test i) (Rsp.evaluation i)).cutoffDomain c := hz
            rw [agree.1] at h0
            exact h0
          have hz2 : z ∈ (E₀ i).cutoffDomain (cast K.cutoffType c) := by
            have h0 : z ∈ (E i).cutoffDomain (cast K.cutoffType.symm (cast K.cutoffType c)) := by
              rw [derivativeMonotoneForward_cast_symm_cast K.cutoffType c]
              exact hz'
            exact h0
          have hmain := Rsp.cutoff_overlap i (cast K.cutoffType c) word z hz1 hz2
          have hgoal : ((Rsp.evaluation i).cutoff (cast K.cutoffType c)).jet word z =
              ((E i).cutoff c).jet word z := by
            have h1 : ((E₀ i).cutoff (cast K.cutoffType c)).jet word z =
                ((E i).cutoff (cast K.cutoffType.symm (cast K.cutoffType c))).jet word z := rfl
            rw [h1, derivativeMonotoneForward_cast_symm_cast K.cutoffType c] at hmain
            exact hmain
          have h2 : ((M.evaluateOn R'' _ hPO (Rsp.family.test i) (Rsp.evaluation i)).cutoff c).jet word z =
              ((Rsp.evaluation i).cutoff (cast K.cutoffType c)).jet word z := agree.2 word z hz
          exact h2.trans hgoal
        threshold := Rsp.threshold
        seed_coverage := fun i z time => coverAt_preparedOverlayEvaluation hcover hPO
          (Rsp.evaluation i) (Rsp.seed_coverage i z time)
        threshold_expressions := Rsp.threshold_expressions
        retained_threshold_expressions := Rsp.retained_threshold_expressions
        family_threshold_expressions := Rsp.family_threshold_expressions
        family_ready := Rsp.family_ready
        family_logarithm := fun i sign j z hz => Rsp.family_logarithm i sign j z
          ((Rsp.family.test i).weaken_domain_subset hWQ hz)
        full_forward_ray := fun i u hu hr sign => by
          rw [derivativeMonotoneForward_firstBand K]
          exact (Rsp.family.test i).mem_weaken_domain_of_backstep hWQ rfl
            (Rsp.full_forward_ray i u hu hr sign)
        lifts := fun i sign j =>
          (congrFun (congrFun (M.evaluateOverlay_lift hPO (Rsp.evaluation i)) sign) j).trans
            ((Rsp.lifts i sign j).trans
              (congrFun (congrFun (show (E₀ i).lift = (E i).lift from rfl) sign) j)) }

/-- The literal source family and full source evaluation of the response.
The identity includes ordinary domains and total real references through the
whole family, rather than only values of the ordinary functions.
The selected evaluation preserves coverage at the original seed points,
03-separation.tex:91–147 and 04-calculus.tex:95–109,356–402. -/
theorem derivativeMonotoneForwardResponse_source
    (D : PacketData C) (K : DerivativeConstruction C S slot)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn)
    (hcut : DerivativeCutoffSources K)
    (select : DerivBoundsSelection K) (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (derivativeMonotonePlan D K R).working ι)
    (h : A.Covers (derivativeMonotonePlan D K R).comparisons) (hr : derivativeMonotoneFamilyRooms D K R ι A)
    (E : ∀ i, PacketFlagEvaluation K.core (A.test i)) :
    let source := derivativeMonotoneBaseResponse D K R ι A h hr E
    let output := derivativeMonotoneForwardResponse D K hcover hcut select R ι A h hr E
    output.family = source.family.weaken
      (PacketRequest.overlay_refines_right
        ((K.evaluationMap.refines _).trans (derivativeMonotoneForward_refines D K R))) rfl ∧
      HEq output.evaluation
        (fun i => K.evaluationMap.evaluateOverlay (derivativeMonotoneForward_refines D K R)
          (source.evaluation i)) := by
  exact ⟨rfl, HEq.rfl⟩

end Hilbert16.InversePackets.DatumEstimates
