import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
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
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.PacketCalculus.SourceDemand.CanonicalRequests
import Hilbert16.PacketCalculus.SourceDemand.CapSensitivity
import Hilbert16.PacketCalculus.SourceDemand.Pending.CapturedForwardAnchors.Caps
import Hilbert16.PacketCalculus.SourceDemand.PolynomialGrowth
import Hilbert16.PacketCalculus.SourceDemand.PolynomialRequests
/-!
# Label growth on a polynomial overlay of a captured base family

A smaller request becomes a growth extension of the unit-cap raised demand.
Preparing it and restricting caps returns a growth extension of the captured
base. The base growth constant travels back to the original request by shape.
Source: 03-separation.tex:93–103; 04-calculus.tex:245–313,288–310.
-/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceDemand

open Hilbert16.Blueprint

set_option maxHeartbeats 1600000

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- Label growth of extensions of `R` on the overlay of the unit-cap raised demand. -/
theorem capturedOverlayGrowth (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C) (R : PacketRequest m n k b)
    {ι : Type} {Q : PacketRequest m n k b}
    {fam : ControlledPacketTests F b Q ι}
    {E : ∀ i, PacketEvaluation C (fam.test i)}
    (hPO : ((polyOrdinaryFullMap (polySourceTuple A evalMap) p).prepare
        (polyRaised A evalMap p D (withUniformCaps R 1 zero_lt_one))).Refines Q)
    (hbase : ∀ L₀ : PacketRequest m n k b,
      L₀.GrowthExtension (polyCapturedBaseRequest A evalMap p D R) →
      PacketLabelGrowth fam E L₀ (D.uniform_forward_anchors.growthBound L₀))
    (L : PacketRequest m n k b) (hL : L.GrowthExtension R) :
    PacketLabelGrowth
      (fam.weaken (PacketRequest.overlay_refines_right
        (((polyOrdinaryFullMap (polySourceTuple A evalMap) p).refines
            (polyRaised A evalMap p D (withUniformCaps R 1 zero_lt_one))).trans hPO)) rfl)
      (fun i => (polyOrdinaryFullMap (polySourceTuple A evalMap) p).evaluateOverlay hPO (E i))
      L (polyCapturedGrowthBound A evalMap p D L) := by
  let M := polyOrdinaryFullMap (polySourceTuple A evalMap) p
  let U := withUniformCaps R 1 zero_lt_one
  let Sreq := polyRaised A evalMap p D U
  let L₁ := withUniformCaps L 1 zero_lt_one
  have hL₁U : L₁.GrowthExtension U := uniformCaps_growthExtension hL 1 zero_lt_one
  have hL₁S : L₁.GrowthExtension Sreq :=
    hL₁U.trans (polyRaised_growthExtension (A := A) (evalMap := evalMap) (p := p) (D := D) U)
  have hprepRaw : (M.prepare L₁).GrowthExtension (M.prepare Sreq) :=
    M.prepare_growthExtension L₁ Sreq hL₁S
  have hprep : (M.prepare L₁).GrowthExtension (polyBaseRequest A evalMap p D U) := by
    rw [polyRaisedPrep_eq] at hprepRaw
    exact hprepRaw
  let prepActual := restrictCaps (M.prepare L₁)
    R.maximumJoinEpsilon R.maximumJoinEpsilon_positive
  have hExt : prepActual.GrowthExtension (polyCapturedBaseRequest A evalMap p D R) :=
    cap_growthExtension hprep R.maximumJoinEpsilon R.maximumJoinEpsilon_positive
  have hg0 := hbase prepActual hExt
  have hK : D.uniform_forward_anchors.growthBound prepActual =
      D.uniform_forward_anchors.growthBound (M.prepare L₁) :=
    D.uniform_forward_anchors.growthBound_sameShape _ _ ⟨rfl, rfl, rfl, rfl⟩
  rw [hK] at hg0
  have hg1 : PacketLabelGrowth fam E (M.prepare L₁)
      (D.uniform_forward_anchors.growthBound (M.prepare L₁)) :=
    PacketLabelGrowth.of_sameShape (L := M.prepare L₁) (L' := prepActual)
      ⟨rfl, rfl, rfl, rfl⟩ hg0
  have hout : PacketLabelGrowth
      (fam.weaken (PacketRequest.overlay_refines_right ((M.refines Sreq).trans hPO)) rfl)
      (fun i => M.evaluateOverlay hPO (E i))
      L₁ (M.growthTransport L₁ (D.uniform_forward_anchors.growthBound (M.prepare L₁))) :=
    M.growthOfBase ι Sreq Q hPO fam E L₁ _ hL₁S hg1
  have hconst : M.growthTransport L₁ (D.uniform_forward_anchors.growthBound (M.prepare L₁)) =
      polyCapturedGrowthBound A evalMap p D L₁ := rfl
  rw [hconst] at hout
  have hshape : L.SameGrowthShape L₁ := ⟨rfl, rfl, rfl, rfl⟩
  have hgb : polyCapturedGrowthBound A evalMap p D L₁ =
      polyCapturedGrowthBound A evalMap p D L :=
    PacketRequest.transport_sameShape M.growthControlInvariant
      D.uniform_forward_anchors.growthBound_sameShape L₁ L ⟨rfl, rfl, rfl, rfl⟩
  rw [hgb] at hout
  exact PacketLabelGrowth.of_sameShape hshape hout

end Hilbert16.PacketCalculus.SourceDemand
