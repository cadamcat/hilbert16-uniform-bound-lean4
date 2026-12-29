import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.PacketCalculus.SourceDemand.PolynomialSeeds
import Hilbert16.PacketCalculus.SourceDemand.PolynomialData
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.DerivativeTransport.Overlay
/-! # Rooms and retained inputs at a captured polynomial base family -/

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

end Hilbert16.InversePackets.DatumEstimates
