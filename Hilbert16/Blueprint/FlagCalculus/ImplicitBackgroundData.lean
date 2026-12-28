import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases.ImplicitGraphPacketAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketData
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ImplicitTailAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TailDataTransport
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
/-! # Full background data retained by an actual implicit graph -/

noncomputable section

namespace Hilbert16.Blueprint

/-- Changing the displayed start and ordinary coefficient representatives
preserves the full data when the actual tree and raw functions agree. -/
def LaterTailData.transportAtStart
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {start finish : Fin (m + 1)}
    {V : LaterTailAtlas Tag F n b start} {W : LaterTailAtlas Tag F n b finish}
    (hstart : start = finish) (htree : V.tree = W.tree) (hraw : V.raw = W.raw)
    (D : LaterTailData C V) : LaterTailData C W := by
  cases hstart
  exact Classical.choice
    (later_tail_data_transport_proof Tag m n k F b C start V W htree hraw D)

namespace ImplicitGraphPacketData

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
  {S : RealSquarePacketSystem P} {R : PacketRealImplicitRoom S}
  {B : RealOrdinaryBranch R.problem} {tails : AmbientCoefficientTails S}
  {basis : OldImplicitTailBasis S} {L : OldImplicitTailLibrary S tails basis}
  {G : LiftedImplicitGraph S R B} {A : ImplicitTailAtlases L G}
  {C : ImplicitGraphPacketAtlases A}

/-- The selected graph retains differentiated histories on its own
background atlases at every valid prefix.
Source: `04-calculus.tex:101–127,141–158,1068–1087`. -/
def backgroundTailData (D : ImplicitGraphPacketData C) : BackgroundTailData C.context :=
  D.contextBackgrounds

end ImplicitGraphPacketData

#print axioms LaterTailData.transportAtStart
#print axioms ImplicitGraphPacketData.backgroundTailData

end Hilbert16.Blueprint
