import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolyPlannedEstimates
import Hilbert16.PacketCalculus.Pending.PolySideNeedRaise
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolyBounds
import Hilbert16.PacketCalculus.PolyRawInput
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.SourceDemand.CanonicalRequests
import Hilbert16.PacketCalculus.SourceDemand.CapSensitivity
import Hilbert16.PacketCalculus.SourceDemand.Pending.RestrictCapsGrowthExtension
import Hilbert16.PacketCalculus.SourceDemand.Pending.RestrictCapsSelf
import Hilbert16.PacketCalculus.SourceDemand.PolynomialPlan
import Hilbert16.PacketCalculus.SourceDemand.PolynomialRequests
import Hilbert16.PacketCalculus.SourceDemand.PolynomialSeeds
/-!
# Responses at captured polynomial demands

One response of the base packet is selected at the actual restricted base
request. Its family, bounds and determinations supply the polynomial
response. No cap invariance of an arbitrary input plan or map is assumed.
Source: 04-calculus.tex:46–77,93–109,288–310,407–452.
-/

noncomputable section

set_option maxHeartbeats 1600000

namespace Hilbert16.PacketCalculus.SourceDemand

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- The response on the actual captured polynomial plan, obtained from one
base response with the original family and retained determinations. -/
def polyCapturedPlannedResponse (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R : PacketRequest m n k b) (ι : Type)
    (A' : ControlledPacketTests F b (polyCapturedPreparedPlan A evalMap p D R).working ι)
    (h : A'.Covers (polyCapturedPreparedPlan A evalMap p D R).comparisons)
    (hr : polyCapturedFamilyRooms A evalMap p D R ι A')
    (E : ∀ i, PacketFlagEvaluation (polyOrdinaryTerminalCore A p) (A'.test i)) :
    FlagPacketResponse A' E :=
  let U := withUniformCaps R 1 zero_lt_one
  let M := polyOrdinaryFullMap (polySourceTuple A evalMap) p
  let S := polyRaised A evalMap p D U
  let prep := polyPrep A evalMap p D U
  let prepActual := restrictCaps prep R.maximumJoinEpsilon R.maximumJoinEpsilon_positive
  let base := polyCapturedBaseRequest A evalMap p D R
  let Q := (D.plan base).working
  let A₀ : ControlledPacketTests F b Q ι := polyTestsRetype A'
  let E₀ : ∀ i, PacketFlagEvaluation C (A₀.test i) := polynomialSeedToBase A' E
  let Rsp := polyCapturedBaseResponse A evalMap p D R ι A' h hr E
  let A₂ := Rsp.family
  let E₂ := Rsp.evaluation
  let B₂ := Rsp.bounds
  let hPO : (M.prepare S).Refines Q := by
    rw [polyRaisedPrep_eq]
    exact (restrictCaps_refines_self _ R.maximumJoinEpsilon
      R.maximumJoinEpsilon_positive).trans (D.plan base).refines
  let hWQ : (S.overlay Q).Refines Q :=
    PacketRequest.overlay_refines_right ((M.refines S).trans hPO)
  let K := D.uniform_forward_anchors.growthBound prep
  let hG : PacketLabelGrowth A₂ E₂ (M.prepare S) K := by
    have hExt : prepActual.GrowthExtension base :=
      restrictCaps_growthExtension (polyPrepared_growthExtension_base A evalMap p D U)
        R.maximumJoinEpsilon R.maximumJoinEpsilon_positive
    have hg := D.planned_growth base ι A₀ h hr E₀ prepActual hExt
    have hK : D.uniform_forward_anchors.growthBound prepActual = K :=
      D.uniform_forward_anchors.growthBound_sameShape prepActual prep ⟨rfl, rfl, rfl, rfl⟩
    rw [hK] at hg
    rw [polyRaisedPrep_eq]
    exact PacketLabelGrowth.raiseSideWeight
      (PacketLabelGrowth.of_sameShape (L := prep) (L' := prepActual)
        ⟨rfl, rfl, rfl, rfl⟩ hg)
  let hside : M.sideNeed S K ≤ S.minimumSideWeight := by
    change polySideNeed (polySourceTuple A evalMap) p
      ((polySrc A p D U).raiseSideWeight (polyRaise A evalMap p D U)) K ≤
      ((polySrc A p D U).raiseSideWeight (polyRaise A evalMap p D U)).minimumSideWeight
    rw [polySideNeed_raiseSideWeight]
    exact le_max_right _ _
  let H := Classical.choice
    (polyRawInput_exists (polySourceTuple A evalMap) p hPO ι A₂ E₂ B₂ K hG hside)
  let B_out := polyDifferentiatedBoundsOfBase A evalMap p hPO ι A₂ E₂ B₂ H
  { family := A₂.weaken hWQ rfl
    evaluation := fun i => M.evaluateOverlay hPO (E₂ i)
    bounds := B_out
    same_inputs := Rsp.same_inputs
    domain_subset := fun i sign j _ hz => Rsp.domain_subset i sign j
      ((A₂.test i).weaken_domain_subset hWQ hz)
    side_weight := Rsp.side_weight
    side_power := Rsp.side_power
    epsilon := Rsp.epsilon
    contours := fun i sign j u hu hv => Rsp.contours i sign j u
      (by rw [(A₂.test i).geometry.common_start]; exact
        ((A₂.test i).commonStart_le_weakenCut hWQ).trans_lt hu) hv
    side_defining := fun i sign j z hz => Rsp.side_defining i sign j z
      ((A₂.test i).weaken_domain_subset hWQ hz)
    cutoff_overlap := fun i c word z hz hz' =>
      Rsp.cutoff_overlap i c word z hz (show z ∈ (E₀ i).cutoffDomain c from hz')
    threshold := Rsp.threshold
    seed_coverage := fun i z time =>
      coverAt_preparedOverlayEvaluation M.coverage hPO (E₂ i) (Rsp.seed_coverage i z time)
    threshold_expressions := Rsp.threshold_expressions
    retained_threshold_expressions := Rsp.retained_threshold_expressions
    family_threshold_expressions := Rsp.family_threshold_expressions
    family_ready := Rsp.family_ready
    family_logarithm := fun i sign j z hz => Rsp.family_logarithm i sign j z
      ((A₂.test i).weaken_domain_subset hWQ hz)
    full_forward_ray := fun i u hu hr sign =>
      (A₂.test i).mem_weaken_domain_of_backstep hWQ rfl (Rsp.full_forward_ray i u hu hr sign)
    lifts := fun i sign j =>
      (congrFun (congrFun (M.evaluateOverlay_lift hPO (E₂ i)) sign) j).trans
        (Rsp.lifts i sign j) }

end Hilbert16.PacketCalculus.SourceDemand
