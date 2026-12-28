import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.OverlayTransportForwardFamilies
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Aimed
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Background
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Probes
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Rebase
import Hilbert16.PacketCalculus.Pending.PolyPrepareKeepsIn
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.PacketCalculus.PreparedEvaluation
/-! # Forward family clauses of the polynomial packet -/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/- The selected families are overlays of certified base families, with the polynomial growth
transport applied both to the family and to each of its histories. Aimed families use the initial
control plan. Probes prepare their prescribed request directly and narrow its ordinary room while
keeping its controls. For a later request, the fitted-room retention of the evaluation preparation
keeps the requested room in the prepared base demand. Restoring this room on the base join allows
the base rebase clause to continue on the same paths with one common shift. Overlaying its output
preserves the paths, lifts, retained contours and thresholds. The successor clause is the case
where the ordinary room stays fixed. -/
/-- The family clauses of the polynomial packet.
Source: 03-separation.tex:91–105,1148–1166,1211–1299,1335–1374; 04-calculus.tex:245–313. -/
theorem poly_forwardFamilies (A : PacketTuple C s) (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (reads : ∀ i, PreparationReadsWords (evalMap i).prepare) :
    ForwardFamilyClauses (polyOrdinaryAvailability A evalMap p D reads)
      D.uniform_forward_anchors.rateConstant
      (fun L => polyGrowthTransport (polySourceTuple A evalMap) p L
        (D.uniform_forward_anchors.growthBound
          ((polyOrdinaryEvaluationMap (polySourceTuple A evalMap) p).prepare L)))
      (D.uniform_forward_anchors.TransportCertificate
        (V' := polyOrdinaryAvailability A evalMap p D reads) PolyHistory.baseHistory
        D.uniform_forward_anchors.rateConstant
        (fun L => polyGrowthTransport (polySourceTuple A evalMap) p L
          (D.uniform_forward_anchors.growthBound
            ((polyOrdinaryEvaluationMap (polySourceTuple A evalMap) p).prepare L)))) := by
  exact ⟨CertifiedRebaseClause.toCertifiedSuccessorGrowthClause _ _ _ _
      (PolyForwardFamilies.rebase A evalMap p D reads),
    PolyForwardFamilies.probes A evalMap p D reads,
    PolyForwardFamilies.aimed A evalMap p D reads,
    PolyForwardFamilies.rebase A evalMap p D reads⟩

end Hilbert16.PacketCalculus
