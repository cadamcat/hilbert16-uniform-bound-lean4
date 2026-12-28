import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.BoundedCoarseReduction
import Hilbert16.CleanRoom.Tools.BoundedExit
import Hilbert16.CleanRoom.Tools.ClosedBoundedRequest
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.FrontRecordsLift
import Hilbert16.CleanRoom.Tools.FrontRecordsSlotCopy
import Hilbert16.CleanRoom.Tools.PlacedClosedStart
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RegularPrefixReceipt
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.StartRoomAlongWith
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.Tools.ZeroAfterAnchors
/-! # The front copy of a bounded lift from the room of closed starts

The front copy which moves all records of a bounded lift exists once every
closed start keeps, at every stage of its new chart, its anchors moved by a
vanishing amount on its inserted ordinary inputs and on its added free inputs.
Source: `04-calculus.tex:1107–1137`,
`05-elimination.tex:84–98,110–115,233–262,383–401,624–626,750–803`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- Every closed start keeps, at every stage of its new chart and along every
selection of the anchors there, the anchors moved by a vanishing amount on the
inserted ordinary inputs and on the free inputs which it adds.
Source: `04-calculus.tex:1121–1125`, `05-elimination.tex:96–98,110–115,139–143,624–626`. -/
def ClosedStartRoom (source : RootCertificate P A) : Prop :=
  ∀ {X D : Endpoint source} (p : Retention X D) (s : ℕ → ℕ), p.Closed s →
    D.RoomForMoves (D.n - X.n) p.freshFree

variable {origin : RootCertificate P A}

/-- The front copy which moves all records, from the room of closed starts. -/
theorem frontRecordsCopy_of_room (fixed : ClosedResidualsFixed origin.prepared)
    (room : ClosedStartRoom origin.prepared) : FrontRecordsCopy origin := by
  intro given X W' U' D i order C receipt VV r M ok profile ρ closedV stored reading invariant bounds
    positiveV decay roomV quietV
  obtain ⟨U'', D', VV', M', ok', profile', ρ', τ, hτ, _, instrU, stillU, rest⟩ :=
    front_records_lift (origin := origin) given.1 fixed receipt VV M ok profile ρ closedV stored reading invariant bounds
      positiveV decay roomV quietV (room VV.retention VV.clock closedV)
  exact ⟨U'', D', VV', M', ok', profile', ρ', τ, hτ, instrU, stillU, rest⟩

#print axioms frontRecordsCopy_of_room

end Hilbert16.CleanRoom.InductionCases
