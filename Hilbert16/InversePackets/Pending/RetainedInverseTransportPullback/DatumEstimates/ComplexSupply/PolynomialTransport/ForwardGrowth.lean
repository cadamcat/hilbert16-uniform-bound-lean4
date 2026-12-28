import Hilbert16.Blueprint.Controls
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
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.PacketCalculus.SourceDemand.PolynomialGrowth
/-! # Request growth on polynomial evaluations -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.InversePackets.DatumEstimates
open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.PacketCalculus.SourceDemand
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- Forward growth at a smaller finite demand from the same source family
and evaluations. The output uses the numerical controls of the overlay and
the labels of the smaller demand.
Source: 03-separation.tex:93–103; 04-calculus.tex:245–313. -/
theorem polynomialForward_labelGrowth
    (T : PacketTuple C s) (evalMap : ∀ i, LooseEvaluationMap C (T.core i))
    (p : PacketPolynomial s) (D : PacketData C) {S Q : PacketRequest m n k b} {ι : Type}
    (hprep : ((polyOrdinaryFullMap (polySourceTuple T evalMap) p).prepare S).Refines Q)
    (family : ControlledPacketTests F b Q ι) (evaluation : ∀ i, PacketEvaluation C (family.test i))
    (growth : ∀ L : PacketRequest m n k b, L.Refines Q →
      PacketLabelGrowth family evaluation L (D.uniform_forward_anchors.growthBound L))
    (L : PacketRequest m n k b) (refines : L.Refines (S.overlay Q)) :
    let M := polyOrdinaryFullMap (polySourceTuple T evalMap) p
    let out := family.weaken (PacketRequest.overlay_refines_right ((M.refines S).trans hprep)) rfl
    PacketLabelGrowth out (fun i => M.evaluateOverlay hprep (evaluation i)) L
      (polyCapturedGrowthBound T evalMap p D L) := by
  let M := polyOrdinaryFullMap (polySourceTuple T evalMap) p
  let demand := L.overlay S
  obtain ⟨labels, _, words, uses, _, _, transitions, _, _, _, _, _, _, _⟩ := refines
  have extension : demand.GrowthExtension S :=
    ⟨⟨labels, Subset.rfl, words, uses, le_rfl, fun _ => le_rfl, transitions, Subset.rfl,
      le_rfl, le_rfl, le_rfl, Set.Subset.rfl, Set.Subset.rfl, fun _ h => h⟩,
      rfl, words, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have paid : (M.prepare demand).Refines Q :=
    (M.prepare_growthExtension demand S extension).refines.trans hprep
  have labelsGrow := M.growthOfBase ι S Q hprep family evaluation demand _ extension
    (growth (M.prepare demand) paid)
  have sameGrowth : polyCapturedGrowthBound T evalMap p D demand =
      polyCapturedGrowthBound T evalMap p D L :=
    PacketRequest.transport_sameShape M.growthControlInvariant
      D.uniform_forward_anchors.growthBound_sameShape demand L ⟨rfl, rfl, rfl, rfl⟩
  change PacketLabelGrowth _ _ demand (polyCapturedGrowthBound T evalMap p D demand) at labelsGrow
  rw [sameGrowth] at labelsGrow
  exact PacketLabelGrowth.of_sameShape (L := L) (L' := demand) ⟨rfl, rfl, rfl, rfl⟩ labelsGrow

#print axioms polynomialForward_labelGrowth

end Hilbert16.InversePackets.DatumEstimates
