import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolyPlannedEstimates
import Hilbert16.PacketCalculus.SourceDemand.PolynomialPlan
import Hilbert16.PacketCalculus.SourceDemand.PolynomialRequests
/-!
# Seed families of a captured polynomial plan

The actual polynomial family is read at the selected base request without
changing its independent inputs, determinations, geometry or common bounds.
Source: 04-calculus.tex:46–77,93–109,288–310.
-/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceDemand

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- Read the retained polynomial seed determinations as base determinations
on the same tests. -/
def polynomialSeedToBase {A : PacketTuple C s} {p : PacketPolynomial s}
    {S Q : PacketRequest m n k b} {ι : Type}
    (A' : ControlledPacketTests F b (S.overlay Q) ι)
    (E : ∀ i, PacketFlagEvaluation (polyOrdinaryTerminalCore A p) (A'.test i)) :
    ∀ i, PacketFlagEvaluation C ((polyTestsRetype A').test i) :=
  fun i =>
    { lift := (E i).lift
      root_lifts := (E i).root_lifts
      background := (E i).background
      logarithm := (E i).logarithm
      background_lift := (E i).background_lift
      logarithm_lift := (E i).logarithm_lift
      background_identity := (E i).background_identity
      logarithm_identity := (E i).logarithm_identity
      cutoffDomain := (E i).cutoffDomain
      cutoff := (E i).cutoff }

/-- The admission predicate is the base packet's predicate on this same
retyped family at the actual captured base request. -/
def polyCapturedFamilyRooms (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C) (R : PacketRequest m n k b) (ι : Type)
    (A' : ControlledPacketTests F b (polyCapturedPreparedPlan A evalMap p D R).working ι) :
    Prop :=
  D.familyRooms (polyCapturedBaseRequest A evalMap p D R) ι (polyTestsRetype A')

/-- The captured polynomial plan asks its responses on every family in the angular rooms of its
request that the terminal core evaluates: the base datum asks them on the same tests.
Source: `04-calculus.tex:34–52`; `03-separation.tex:91–99`. -/
theorem polyCapturedFamilyRooms_angular (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C) (R : PacketRequest m n k b) (ι : Type)
    (A' : ControlledPacketTests F b (polyCapturedPreparedPlan A evalMap p D R).working ι)
    (admission : FamilyAdmittedAt D.carrier A' (D.familyReserve (polyCapturedBaseRequest A evalMap p D R)))
    (E : ∀ i, PacketFlagEvaluation (polyOrdinaryTerminalCore A p) (A'.test i)) :
    polyCapturedFamilyRooms A evalMap p D R ι A' :=
  D.familyRooms_angular (polyCapturedBaseRequest A evalMap p D R) ι (polyTestsRetype A')
    (polyTestsRetype_admitted D.carrier admission) (polynomialSeedToBase A' E)

/-- The single base response used by the captured polynomial response.
The request, retyped seed family and retained seed determinations are the
actual inputs to the base packet's response factory. -/
def polyCapturedBaseResponse (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R : PacketRequest m n k b) (ι : Type)
    (A' : ControlledPacketTests F b (polyCapturedPreparedPlan A evalMap p D R).working ι)
    (h : A'.Covers (polyCapturedPreparedPlan A evalMap p D R).comparisons)
    (hr : polyCapturedFamilyRooms A evalMap p D R ι A')
    (E : ∀ i, PacketFlagEvaluation (polyOrdinaryTerminalCore A p) (A'.test i)) :
    FlagPacketResponse (polyTestsRetype A') (polynomialSeedToBase A' E) :=
  D.planned_response (polyCapturedBaseRequest A evalMap p D R) ι (polyTestsRetype A')
    h hr (polynomialSeedToBase A' E)

end Hilbert16.PacketCalculus.SourceDemand
