import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.PacketCalculus.SourceDemand.PolynomialData
/-!
# The polynomial packet

Assembly of the polynomial data into the polynomial packet.
Source: 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- Full output data for `polyOrdinaryTerminalCore A p`.
Source: 04-calculus.tex:245–313. -/
def polyOrdinaryPacketData (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (reads : ∀ i, PreparationReadsWords (evalMap i).prepare) :
    PacketData (polyOrdinaryTerminalCore A p) :=
  SourceDemand.polyCapturedOrdinaryPacketData A evalMap p D reads

/-- Assembled polynomial packet using `polyOrdinaryTerminalCore A p`.
Source: 04-calculus.tex:245–313. -/
def polyOrdinaryPolynomialPacket (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
    (D : PacketData C)
    (hsame : ∀ i (R : PacketRequest m n k b), ((evalMap i).prepare R).ControlsSame R)
    (hinv : ∀ (i : Fin s) (L L' : PacketRequest m n k b), L.SameGrowthShape L' →
      (∀ K, (evalMap i).growthTransport L K = (evalMap i).growthTransport L' K) ∧
        ((evalMap i).prepare L).SameGrowthShape ((evalMap i).prepare L')) :
    PolynomialPacket A p where
  core := polyOrdinaryTerminalCore A p
  data := polyOrdinaryPacketData A evalMap p D
    (fun i => PreparationReadsWords.of_controlsSame (hsame i))
  path_supply := (polyOrdinaryPacketData A evalMap p D
    (fun i => PreparationReadsWords.of_controlsSame (hsame i))).availability
  evaluationMap := polyOrdinaryPreparedMap (polySourceTuple A evalMap) p hsame hinv
  free_domain := polyOrdinaryTerminalCore_free_domain A p
  actual := polyOrdinaryCentralOperation A p
  formal := fun sign => polyOrdinaryTerminalCore_formal A p sign

end Hilbert16.PacketCalculus

namespace Hilbert16.Blueprint.Packages

/-- Polynomial expressions in packets of one context are packets, with the
finite convolution of their trees.
Source: 04-calculus.tex:245–313. -/
theorem packet_polynomial_calculus_proof
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (D : PacketData C)
    (_V : PacketPathSupply C D) {s : ℕ} (A : PacketTuple C s)
    (evalMap : ∀ i, PreparedPacketEvaluationMap C (A.core i))
    (p : PacketPolynomial s) :
    Nonempty (PolynomialPacket A p) :=
  ⟨Hilbert16.PacketCalculus.polyOrdinaryPolynomialPacket A (fun i => (evalMap i).toLoose) p D
    (fun i R => (evalMap i).controlsSame R) (fun i => (evalMap i).growthControlInvariant)⟩

end Hilbert16.Blueprint.Packages
