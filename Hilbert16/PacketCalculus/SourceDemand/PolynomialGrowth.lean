import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.GrowthTransportShape
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolyPlannedEstimates
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.SourceDemand.CanonicalRequests
import Hilbert16.PacketCalculus.SourceDemand.CapSensitivity
import Hilbert16.PacketCalculus.SourceDemand.Pending.RestrictCapsGrowthExtension
import Hilbert16.PacketCalculus.SourceDemand.Pending.RestrictCapsSelf
import Hilbert16.PacketCalculus.SourceDemand.Pending.UniformCapsGrowthExtension
import Hilbert16.PacketCalculus.SourceDemand.PolynomialPlan
import Hilbert16.PacketCalculus.SourceDemand.PolynomialRequests
import Hilbert16.PacketCalculus.SourceDemand.PolynomialResponse
import Hilbert16.PacketCalculus.SourceDemand.PolynomialSeeds
/-!
# Request growth on captured polynomial responses

Growth of a smaller request is read at its canonical cap representative,
then transferred back by the existing shape invariance of growth. The
actual base response is selected only once at the restricted base demand.
Source: 04-calculus.tex:46–77,288–310.
-/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceDemand

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- The polynomial growth constant on prepared input labels. It reads only
the growth shape, as do both factors of this transport. -/
def polyCapturedGrowthBound (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C) (L : PacketRequest m n k b) : ℝ :=
  polyGrowthTransport (polySourceTuple A evalMap) p L
    (D.uniform_forward_anchors.growthBound
      ((polyOrdinaryEvaluationMap (polySourceTuple A evalMap) p).prepare L))

/-- Every smaller finite demand has its request-level growth bound on the
actual captured polynomial response. -/
theorem polyCapturedPlannedGrowth (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R : PacketRequest m n k b) (ι : Type)
    (A' : ControlledPacketTests F b (polyCapturedPreparedPlan A evalMap p D R).working ι)
    (h : A'.Covers (polyCapturedPreparedPlan A evalMap p D R).comparisons)
    (hr : polyCapturedFamilyRooms A evalMap p D R ι A')
    (E : ∀ i, PacketFlagEvaluation (polyOrdinaryTerminalCore A p) (A'.test i))
    (L : PacketRequest m n k b) (hL : L.GrowthExtension R) :
    PacketLabelGrowth (polyCapturedPlannedResponse A evalMap p D R ι A' h hr E).family
      (polyCapturedPlannedResponse A evalMap p D R ι A' h hr E).evaluation L
      (polyCapturedGrowthBound A evalMap p D L) := by
  let U := withUniformCaps R 1 zero_lt_one
  let L₁ := withUniformCaps L 1 zero_lt_one
  let M := polyOrdinaryFullMap (polySourceTuple A evalMap) p
  let S := polyRaised A evalMap p D U
  let base := polyCapturedBaseRequest A evalMap p D R
  let Q := (D.plan base).working
  let A₀ : ControlledPacketTests F b Q ι := polyTestsRetype A'
  let E₀ : ∀ i, PacketFlagEvaluation C (A₀.test i) := polynomialSeedToBase A' E
  let Rsp := polyCapturedBaseResponse A evalMap p D R ι A' h hr E
  have hPO : (M.prepare S).Refines Q := by
    rw [polyRaisedPrep_eq]
    exact (restrictCaps_refines_self _ R.maximumJoinEpsilon
      R.maximumJoinEpsilon_positive).trans (D.plan base).refines
  have hL₁ : L₁.GrowthExtension S :=
    (withUniformCaps_growthExtension hL 1 zero_lt_one).trans
      (polyRaised_growthExtension (A := A) (evalMap := evalMap) (p := p) (D := D) U)
  have hprep : (M.prepare L₁).GrowthExtension (polyBaseDemandCapture A evalMap p D R) := by
    have h₀ := M.prepare_growthExtension L₁ S hL₁
    rw [polyRaisedPrep_eq] at h₀
    exact h₀
  let prepActual := restrictCaps (M.prepare L₁)
    R.maximumJoinEpsilon R.maximumJoinEpsilon_positive
  have hExt : prepActual.GrowthExtension base :=
    restrictCaps_growthExtension hprep R.maximumJoinEpsilon R.maximumJoinEpsilon_positive
  have hg := D.planned_growth base ι A₀ h hr E₀ prepActual hExt
  have hK : D.uniform_forward_anchors.growthBound prepActual =
      D.uniform_forward_anchors.growthBound (M.prepare L₁) :=
    D.uniform_forward_anchors.growthBound_sameShape prepActual (M.prepare L₁)
      ⟨rfl, rfl, rfl, rfl⟩
  rw [hK] at hg
  have hg' := PacketLabelGrowth.of_sameShape (L := M.prepare L₁) (L' := prepActual)
    ⟨rfl, rfl, rfl, rfl⟩ hg
  have hout : PacketLabelGrowth
      (polyCapturedPlannedResponse A evalMap p D R ι A' h hr E).family
      (polyCapturedPlannedResponse A evalMap p D R ι A' h hr E).evaluation L₁
      (polyCapturedGrowthBound A evalMap p D L₁) :=
    M.growthOfBase ι S Q hPO Rsp.family Rsp.evaluation L₁
      (D.uniform_forward_anchors.growthBound (M.prepare L₁)) hL₁ hg'
  have hG : polyCapturedGrowthBound A evalMap p D L₁ = polyCapturedGrowthBound A evalMap p D L :=
    PacketRequest.transport_sameShape M.growthControlInvariant
      D.uniform_forward_anchors.growthBound_sameShape L₁ L ⟨rfl, rfl, rfl, rfl⟩
  rw [hG] at hout
  exact PacketLabelGrowth.of_sameShape (L := L) (L' := L₁) ⟨rfl, rfl, rfl, rfl⟩ hout

end Hilbert16.PacketCalculus.SourceDemand
