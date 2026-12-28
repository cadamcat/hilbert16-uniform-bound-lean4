import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Cleanup.DifferentiatedCleanup
import Hilbert16.Blueprint.FlagCalculus.ImplicitBackgroundData
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.FiniteTrialAccess
import Hilbert16.Blueprint.FlagCalculus.OwningRoomsData
import Hilbert16.Blueprint.FlagCalculus.PacketComplexTrials.PacketComplexTrialConstruction
import Hilbert16.Blueprint.FlagCalculus.TubeCoherence
import Hilbert16.Blueprint.FlagCalculus.OwningResidualConstruction.OwningResidualConstruction
import Hilbert16.Blueprint.FlagCalculus.OldTrialConstruction
import Hilbert16.Blueprint.FlagCalculus.OwningFiniteSums
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LocalTubeSheets
import Hilbert16.Blueprint.FlagCalculus.RealSubrooms
import Hilbert16.Blueprint.FlagCalculus.TrialReference
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases.ImplicitGraphPacketAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketData
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ImplicitTailAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.JointTrialAccess
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketEstimates
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
/-! # Source capabilities tied to one actual packet construction -/

noncomputable section

namespace Hilbert16.Blueprint

/-- Retained finite plans and full recursive background data for the SAME
packet data. These are separate
from the joint old-trial construction required before another implicit
graph is imposed. Source: 04-calculus.tex:101–158,223–241,1080–1105. -/
structure PacketSourceCapabilities {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (D : PacketData C) where
  planned : PlannedPacketEstimates D
  backgrounds : BackgroundTailData C

namespace ImplicitGraphPacketData

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
  {S : RealSquarePacketSystem P} {R : PacketRealImplicitRoom S}
  {B : RealOrdinaryBranch R.problem} {tails : AmbientCoefficientTails S}
  {basis : OldImplicitTailBasis S} {L : OldImplicitTailLibrary S tails basis}
  {G : LiftedImplicitGraph S R B} {A : ImplicitTailAtlases L G}
  {C : ImplicitGraphPacketAtlases A}

/-- The actual implicit context retains its planned estimates and background
tail data with its original data selector. No capability is inferred from an
arbitrary PacketData object. -/
def contextSourceCapabilities (D : ImplicitGraphPacketData C) :
    PacketSourceCapabilities C.context D.contextData where
  planned := D.contextPlanned
  backgrounds := D.backgroundTailData

/-- Every actual solved real field retains full source capabilities
on its own core and original data. Equality of its backgrounds with the
context is not substituted for the coordinate's actual tail histories.
Source: 04-calculus.tex:141–158,223–241,1006–1105. -/
def realFieldSourceCapabilities (D : ImplicitGraphPacketData C) (i : Fin q) :
    PacketSourceCapabilities (D.realField i).core (D.realField i).data where
  planned := D.realFieldPlanned i
  backgrounds := D.coordinateBackgrounds i

/-- The jointly evaluable solved tuple carries the same coordinate
source capabilities as its actual real fields. -/
def sourceTupleCapabilities (D : ImplicitGraphPacketData C) (i : Fin q) :
    PacketSourceCapabilities (D.sourceTuple.core i) (D.sourceTuple.data i) :=
  D.realFieldSourceCapabilities i

end ImplicitGraphPacketData

#print axioms ImplicitGraphPacketData.realFieldSourceCapabilities
#print axioms ImplicitGraphPacketData.sourceTupleCapabilities
#print axioms ImplicitGraphPacketData.contextSourceCapabilities
end Hilbert16.Blueprint
