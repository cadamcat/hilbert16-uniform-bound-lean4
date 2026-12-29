import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedBandJets
/-! # A tube of the first band about the real ray

When the solved first-band determinations of both signs and the first-band rooms of a test contain the real ray
beyond a start, they contain a tube about it. Its depth is continuous and positive everywhere, and equal beyond a
later start to a depth for which the tube lies in all of them.
Source: `02-flags.tex:581–634`; `03-separation.tex:276–277`; `04-calculus.tex:675–687,905–922`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- The points of a band of a test whose input is covered by the solved logarithms at the mark of the path. -/
def logRoom {Q : PacketRequest m n k b} (T : PacketTest F n b Q) (sign : Bool) (j : Fin m) : Set ℂ :=
  T.input ⁻¹' ⋂ l, liftedTagDomain (solvedLogarithms G sign j l)
    (pathMark G.old S.context.firstBand T.path.freeLog sign j)

/-- The points of both signs of the first band where the solved determinations, the solved logarithms and the rooms
of a test are defined. -/
def firstBandRoom {Q : PacketRequest m n k b} (T : PacketTest F n b Q) : Set ℂ :=
  ⋂ sign : Bool, (solvedDetermination G T sign S.context.firstBand).domain ∩
    ((T.geometry.room sign S.context.firstBand).domain ∩ G.logRoom T sign S.context.firstBand)

end SheetGraph

end Hilbert16.CleanRoom
