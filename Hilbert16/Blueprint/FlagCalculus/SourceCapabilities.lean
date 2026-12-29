import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases.ImplicitGraphPacketAtlases
import Hilbert16.Blueprint.FlagCalculus.SourceTuples
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketEstimates
import Hilbert16.Blueprint.FlagCalculus.Cleanup.CleanedTransitionFormula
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

end ImplicitGraphPacketData

end Hilbert16.Blueprint
