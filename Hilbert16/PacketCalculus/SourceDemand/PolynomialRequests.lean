import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.SourceDemand.CanonicalPlan
import Hilbert16.PacketCalculus.SourceDemand.CanonicalRequests
import Hilbert16.PacketCalculus.SourceDemand.CapSensitivity
/-!
# Captured polynomial demands

The input and ambient plans and the polynomial preparation are run on one
canonical request. Cap restrictions are applied only after its side demand,
ordinary room and finite source demand have been selected.
Source: 04-calculus.tex:34–54,288–310.
-/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceDemand

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- The complete control demand computed at unit caps. -/
def polyDemandCapture (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (R : PacketRequest m n k b) : PacketRequest m n k b :=
  (polyControlPlan A p D (withUniformCaps R 1 zero_lt_one)).working

/-- A polynomial control plan whose actual caps also respect the original
request. Its room, comparisons and truncations are the captured ones. -/
def polyCapturedControlPlan (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (R : PacketRequest m n k b) :
    PlannedPacketRequest (polyOrdinaryTerminalCore A p) R :=
  canonicalPlan (polyControlPlan A p D) R

/-- The polynomial side demand at the captured finite control request. -/
def polyCapturedSideNeed (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C) (R : PacketRequest m n k b) (K : ℝ) : ℝ :=
  polySideNeed { A with evaluationMap := evalMap } p (polyDemandCapture A p D R) K

/-- The complete prepared and raised base demand before cap restriction.
The arbitrary input plans and maps are read only at the canonical request. -/
def polyBaseDemandCapture (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C) (R : PacketRequest m n k b) :
    PacketRequest m n k b :=
  polyBaseRequest A evalMap p D (withUniformCaps R 1 zero_lt_one)

/-- The actual base request: the captured demand with the original request's
cap restrictions. No plan or side-demand choice is run again. -/
def polyCapturedBaseRequest (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C) (R : PacketRequest m n k b) :
    PacketRequest m n k b :=
  restrictCaps (polyBaseDemandCapture A evalMap p D R)
    R.maximumJoinEpsilon R.maximumJoinEpsilon_positive

end Hilbert16.PacketCalculus.SourceDemand
