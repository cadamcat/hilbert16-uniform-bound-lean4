import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyOccurrenceCoverage
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
/-! # Polynomial coverage on the prepared source request -/

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- The common preparation includes each operand's preparation. Transport
the input coverage at the same point through each operand and then
evaluate the requested finite polynomial there.
Source: 03-separation.tex:91–112 and 04-calculus.tex:46–77,95–109,245–313. -/
theorem polyOrdinaryEvaluationMap_coverage (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    (operands : ∀ i, PreparedCoverageTransport (A.evaluationMap i).prepare
      (A.evaluationMap i).refines (A.evaluationMap i).evaluateOn) :
    PreparedCoverageTransport (polyOrdinaryEvaluationMap A p).prepare
      (polyOrdinaryEvaluationMap A p).refines (polyOrdinaryEvaluationMap A p).evaluateOn := by
  intro R O hPO T E z covered
  let S := polyOrdinarySourceRequest A.toPacketTuple p (polyTransitionClosure A.toPacketTuple p R)
  let P := commonSourcePreparation A S
  have read : PolyOperandReadsAt A.toPacketTuple A.evaluationMap p R O hPO E z := by
    intro i sign α demand
    have h := (P.source i).trans hPO
    have hi := operands i S O h T E z covered
    exact hi.1 sign α (mainDemandAt_same_backstep T
      (PacketRequest.overlay_refines_right (((A.evaluationMap i).refines S).trans h)) rfl demand)
  exact polyEvalOfBase_coverAt A.toPacketTuple A.evaluationMap p hPO E read covered

end Hilbert16.PacketCalculus
