import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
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
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.Pending.DerivPlannedEstimates
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.ForwardResponse
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotonePlan
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneResponse
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneResponseInput
import Hilbert16.PacketCalculus.PolyAssemblyBase
/-! # Estimates of the source-retaining derivative response

Source: 03-separation.tex:91–105; 04-calculus.tex:108–122,245–313,356–402.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

private theorem derivativeMonotoneForward_control_growth (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) :
    R.GrowthExtension (derivativeMonotoneControlPlan K R).working :=
  ⟨(derivativeMonotoneControlPlan K R).refines, rfl,
    Set.Subset.rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem derivativeMonotoneForward_truncation_ext {T : PacketTree m n b}
    {sign : Bool} {j : Fin m} {α : Space j.val} {M : ℝ}
    {P Q : PrefixTruncation T sign j α M} (h : P.cutoff = Q.cutoff) : P = Q := by
  obtain ⟨cp, dp, tp, ep⟩ := P
  obtain ⟨cq, dq, tq, eq⟩ := Q
  simp only at h
  subst h
  have ht : tp = tq := by
    refine Finset.ext fun a => ?_
    rw [ep a, eq a]
  subst ht
  rfl

/-- All transition truncations and growth bounds belong to the same literal
source-retaining response.
The selected evaluation preserves coverage at the original seed points,
03-separation.tex:91–147 and 04-calculus.tex:95–109,356–402. -/
theorem derivativeMonotoneForwardResponse_estimates
    (D : PacketData C) (K : DerivativeConstruction C S slot)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines
      K.evaluationMap.evaluateOn)
    (hcut : DerivativeCutoffSources K)
    (select : DerivBoundsSelection K) (hselect : DerivBoundsSelectionSpec K select) :
    DerivativeMonotoneResponseEstimates D K (derivativeMonotoneForwardResponse D K hcover hcut select) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro R ι A h hr E t ht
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
    have hSR : R.GrowthExtension R'' :=
      (derivativeMonotoneForward_control_growth K R).trans hWR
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
    have hB' := hselect ι R'' Q hPO Rsp.family Rsp.evaluation κ Rsp.bounds hG hside
    dsimp only [derivativeMonotoneForwardResponse]
    change (B'.transition t ht).truncation = (derivativeMonotonePlan D K R).truncation t ht
    exact hB'.2.1 t ht
  · intro R ι A h hr E l sign j t ht matchAt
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
    have hSR : R.GrowthExtension R'' :=
      (derivativeMonotoneForward_control_growth K R).trans hWR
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
    have hB' := hselect ι R'' Q hPO Rsp.family Rsp.evaluation κ Rsp.bounds hG hside
    dsimp only [derivativeMonotoneForwardResponse]
    change (B'.background_transition l sign j t ht matchAt).truncation =
      (derivativeMonotonePlan D K R).backgroundTruncation l sign j t ht matchAt
    have hcut : (B'.background_transition l sign j t ht matchAt).truncation.cutoff =
        ((D.plan base).backgroundTruncation l sign j t
          ((derivativeMonotoneBase_refines D K R).2.2.2.2.2.2.1 t ht) matchAt).cutoff := by
      refine (hB'.2.2 l sign j t ht matchAt).trans ?_
      rw [D.planned_background base ι A₀ h₀ hr E₀ l sign j t
        (((M.refines R'').trans hPO).2.2.2.2.2.2.1 t ht) matchAt]
    exact derivativeMonotoneForward_truncation_ext hcut
  · intro R ι A h hr E L hL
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
    have hSR : R.GrowthExtension R'' :=
      (derivativeMonotoneForward_control_growth K R).trans hWR
    have hLR : L.GrowthExtension R'' := hL.trans hSR
    have hprep : (M.prepare L).GrowthExtension base := by
      have h := M.prepare_growthExtension L R'' hLR
      rwa [hPrep] at h
    dsimp only [derivativeMonotoneForwardResponse]
    change PacketLabelGrowth (Rsp.family.weaken hWQ rfl)
      (fun i => M.evaluateOverlay hPO (Rsp.evaluation i)) L
      (M.growthTransport L (D.uniform_forward_anchors.growthBound (M.prepare L)))
    exact M.growthOfBase ι R'' Q hPO Rsp.family Rsp.evaluation L
      (D.uniform_forward_anchors.growthBound (M.prepare L)) hLR
      (D.planned_growth base ι A₀ h₀ hr E₀ (M.prepare L) hprep)


end Hilbert16.InversePackets.DatumEstimates
