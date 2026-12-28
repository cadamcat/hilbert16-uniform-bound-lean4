import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.GrowthTransportShape
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Background
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.PacketCalculus.SourceDemand.Pending.CapturedForwardAnchors.Adapter
import Hilbert16.PacketCalculus.SourceDemand.Pending.CapturedForwardAnchors.Clauses
import Hilbert16.PacketCalculus.SourceDemand.Pending.CapturedForwardAnchors.Produce
import Hilbert16.PacketCalculus.SourceDemand.PolynomialAvailability
import Hilbert16.PacketCalculus.SourceDemand.PolynomialGrowth
import Hilbert16.PacketCalculus.SourceDemand.PolynomialPlan
/-! # Forward anchor production at captured polynomial demands -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceDemand

open Hilbert16.Blueprint

/-- The complete forward anchor production for the captured polynomial plan with
its fixed request-level growth constants.
Source: 03-separation.tex:91–105,1148–1166,1211–1299,1335–1374;
04-calculus.tex:245–313,704–794. -/
def polyCapturedForwardAnchors {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {s : ℕ}
    (A : PacketTuple C s) (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (reads : ∀ i, PreparationReadsWords (evalMap i).prepare) :
    UniformForwardAnchorProduction (polyOrdinaryTerminalCore A p)
      (polyCapturedPreparedPlan A evalMap p D) (polyCapturedAvailability A evalMap p D reads) := by
  let M := polyOrdinaryFullMap (polySourceTuple A evalMap) p
  exact {
    targets := fun R => (polyOrdinaryRegime A p D).targets_nonempty _
    growthBound := polyCapturedGrowthBound A evalMap p D
    growthBound_sameShape := PacketRequest.transport_sameShape M.growthControlInvariant
      D.uniform_forward_anchors.growthBound_sameShape
    rateConstant := D.uniform_forward_anchors.rateConstant
    rateConstant_positive := D.uniform_forward_anchors.rateConstant_positive
    produce := fun R T => by
      obtain ⟨I, -, -, h⟩ := polyCapturedSubspaceProduce A evalMap p D reads 0 Fin.elim0 R T
        (fun _ e => e.elim0)
      exact ⟨I, h⟩
    subspace_produce := polyCapturedSubspaceProduce A evalMap p D reads
    next_growth := polyCapturedNextGrowth A evalMap p D reads
    certified := capturedCertified A evalMap p D reads
    certified_background := fun R S cert =>
      PolyForwardFamilies.certified_background reads R _ (certified_toOrdinary A evalMap p D reads cert)
    certified_background_later := fun _ _ cert Q ext held fit =>
      PolyForwardFamilies.certified_background_later reads _ (certified_toOrdinary A evalMap p D reads cert) Q ext held fit
    certified_growth := fun _ _ h => h.2
    forward_families := capturedForwardFamilies A evalMap p D reads
  }

/-- Actual forward anchor production for the captured polynomial plan with
its fixed request-level growth constants.
Source: 03-separation.tex:91–105,1148–1166,1211–1299,1335–1374;
04-calculus.tex:245–313,704–794. -/
theorem polyCapturedForwardAnchors_exists {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {s : ℕ}
    (A : PacketTuple C s) (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (reads : ∀ i, PreparationReadsWords (evalMap i).prepare) :
    ∃ U : UniformForwardAnchorProduction (polyOrdinaryTerminalCore A p)
        (polyCapturedPreparedPlan A evalMap p D) (polyCapturedAvailability A evalMap p D reads),
      U.growthBound = polyCapturedGrowthBound A evalMap p D := by
  exact ⟨polyCapturedForwardAnchors A evalMap p D reads, rfl⟩

end Hilbert16.PacketCalculus.SourceDemand
