import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RestrictionAncestor
import Hilbert16.CleanRoom.Tools.RestrictionAncestorFields
import Hilbert16.CleanRoom.Tools.RestrictionAssembly
import Hilbert16.CleanRoom.Tools.RestrictionAxis
import Hilbert16.CleanRoom.Tools.RestrictionCentered
import Hilbert16.CleanRoom.Tools.RestrictionDerivative
import Hilbert16.CleanRoom.Tools.RestrictionDescent
import Hilbert16.CleanRoom.Tools.RestrictionEquation
import Hilbert16.CleanRoom.Tools.RestrictionFinish
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionPrepare
import Hilbert16.CleanRoom.Tools.RestrictionRegular
import Hilbert16.CleanRoom.Tools.RestrictionReplayFields
import Hilbert16.CleanRoom.Tools.RestrictionReplayIdentity
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RestrictionSolve
import Hilbert16.CleanRoom.Tools.RestrictionSolveReplay
namespace Hilbert16.CleanRoom.InductionCases

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- The exact zero-section construction gives the restriction assertion
once the preceding segment can be replayed on the lower initial chart. -/
theorem restriction_of_replay (origin : RootCertificate P A)
    (replay : RestrictionReplay origin.prepared) : Restriction origin :=
  restriction_from_descent origin sectionDescent replay

#print axioms restriction_of_replay

end Hilbert16.CleanRoom.InductionCases
