import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.BoundedExit
import Hilbert16.CleanRoom.Tools.RestrictionTailRoom
/-! # The leading Taylor reading under selection and product restriction -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E : Endpoint source}

/-- Narrowing the actual real domain after selection preserves the
entire leading Taylor reading of the unchanged paired array. -/
def BoundedTaylorReading.selectedCut {i : Fin (E.d+1)} {p : ℕ}
    (reading : BoundedTaylorReading E i p)
    {s : ℕ → ℕ} (hs : StrictMono s) {U : Set (Space E.n)} {W : Set (Space E.k)}
    (cut : Stage.cuttable E.slots U W) (points : ∀ a, E.anchors.point (s a) ∈ productSet U W) :
    BoundedTaylorReading (E.selectedCut hs cut points).endpoint i p :=
  ⟨reading.nonzero,reading.value,reading.analytic,reading.coefficient,reading.direction,
    reading.top,reading.top_nonzero,reading.gamma,reading.survives,
    reading.argument,reading.derivatives⟩

#print axioms BoundedTaylorReading.selectedCut
end Hilbert16.CleanRoom.InductionCases
