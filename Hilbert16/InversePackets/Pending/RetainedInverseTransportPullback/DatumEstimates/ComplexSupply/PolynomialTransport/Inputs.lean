import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.DerivativeTransport.Overlay
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolyPlannedEstimates
import Hilbert16.PacketCalculus.SourceDemand.PolynomialData
import Hilbert16.PacketCalculus.SourceDemand.PolynomialPlan
import Hilbert16.PacketCalculus.SourceDemand.PolynomialRequests
import Hilbert16.PacketCalculus.SourceDemand.PolynomialSeeds
/-! # Rooms and retained inputs at a captured polynomial base family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.PacketCalculus.SourceDemand

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- The polynomial datum asks the original family room predicate on the
unchanged test at the captured base plan.
Source: 04-calculus.tex:46–57,223–241,288–310. -/
def polynomialDatumRooms (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
    (D : PacketData C) (reads : ∀ i, PreparationReadsWords (evalMap i).prepare)
    (rooms : SupplyRooms C D) :
    SupplyRooms (polyOrdinaryTerminalCore A p)
      (polyCapturedOrdinaryPacketData A evalMap p D reads) where
  holds R ι tests := rooms.holds (polyCapturedBaseRequest A evalMap p D R) ι
    (fun i => datumOverlayTest (tests i))
  family_of _ ι A' h := rooms.family_of _ ι (polyTestsRetype A') h
  selected_angular R ι A' admission E :=
    rooms.selected_angular (polyCapturedBaseRequest A evalMap p D R) ι (polyTestsRetype A')
      (polyTestsRetype_admitted D.carrier admission) (polynomialSeedToBase A' E)

/-- Retyping the captured polynomial family keeps the Taylor order and
the same functions, geometry, bounds and vanishing modulus.
Source: 04-calculus.tex:46–57,223–241,288–310. -/
def polynomialBaseTaylorControl (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
    (D : PacketData C) {R : PacketRequest m n k b} {ι : Type}
    (A' : ControlledPacketTests F b
      (polyCapturedPreparedPlan A evalMap p D R).working ι)
    (H : OrdinaryTaylorControl A'
      (polyCapturedPreparedPlan A evalMap p D R).working.taylorOrder) :
    OrdinaryTaylorControl (polyTestsRetype A')
      (D.plan (polyCapturedBaseRequest A evalMap p D R)).working.taylorOrder := H

/-- The polynomial construction copies the base flag and background atlases.
Their full evaluations and terminal determinations remain available on the
literal base family, separately from the seed used to request main raws.
Source: 03-separation.tex:106–109,132–147; 04-calculus.tex:93–100,245–313. -/
def polynomialBaseAtoms (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
    (D : PacketData C) {R : PacketRequest m n k b} {ι : Type}
    (A' : ControlledPacketTests F b
      (polyCapturedPreparedPlan A evalMap p D R).working ι)
    (E : ∀ i, PacketEvaluation (polyOrdinaryTerminalCore A p) (A'.test i)) (i : ι) :
    PacketFlagAtomEvaluation C ((polyTestsRetype A').test i) where
  toPacketFlagEvaluation := polynomialSeedToBase A' (fun i => (E i).flag) i
  backgroundRawDomain := (E i).backgroundRawDomain
  backgroundRawDomain_open := (E i).backgroundRawDomain_open
  backgroundRaw := (E i).backgroundRaw
  backgroundRaw_lift := (E i).backgroundRaw_lift
  terminalLift := (E i).terminalLift
  backgroundRaw_terminal_lift := (E i).backgroundRaw_terminal_lift
  background_zero_prefix := (E i).background_zero_prefix
  background_zero_value := (E i).background_zero_value

end Hilbert16.InversePackets.DatumEstimates
