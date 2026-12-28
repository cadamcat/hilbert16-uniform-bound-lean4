import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases.ImplicitGraphPacketAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketData
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ImplicitTailAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.ScalarGraphPacketsData
import Hilbert16.Blueprint.FlagCalculus.ScalarGraphSources
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets

/-!
# `realField`

One declaration of `Hilbert16.Blueprint.FlagCalculus.ScalarGraphPackets`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
  {S : RealSquarePacketSystem P} {R : PacketRealImplicitRoom S}
  {B : RealOrdinaryBranch R.problem} {tails : AmbientCoefficientTails S}
  {basis : OldImplicitTailBasis S} {L : OldImplicitTailLibrary S tails basis}
  {G : LiftedImplicitGraph S R B} {A : ImplicitTailAtlases L G}
  {Q : PacketCore Tag F (n + q) (Fin.append b root)}

namespace Packages

end Packages

namespace ImplicitScalarPacket

variable {I : OldScalarGraphPresentation S R B basis Q}
  {C : ImplicitGraphPacketAtlases A} {D : ImplicitGraphPacketData C}
  (V : ImplicitScalarPacket I C D)

end ImplicitScalarPacket

namespace ImplicitScalarPacket

variable {oldField : Elimination.RealPacketField Tag F (n + q) (Fin.append b root)}
  {I : OldScalarGraphPresentation S R B basis oldField.core}
  {C : ImplicitGraphPacketAtlases A} {D : ImplicitGraphPacketData C}
  (V : ImplicitScalarPacket I C D)

/-- The scalar is exactly the original real field on the original
real branch, with its complete new packet and selected path supply. -/
def realField : Elimination.RealPacketField G.Lift F n b where
  core := V.core
  data := V.data
  path_supply := V.data.pathSupply
  value := fun y => oldField.value (realOrdinaryGraphInput y (B.value y))
  analytic := by
    intro y hy
    have hctx : y ∈ C.context.realDomain := by rwa [← V.domain]
    have hG := C.real_subset hctx
    have hsource := G.source_room y hG.1 hG.2
    have hfield : AnalyticAt ℝ oldField.value (realOrdinaryGraphInput y (B.value y)) :=
      oldField.analytic _ (I.real_room y hsource)
    have hgraph : AnalyticAt ℝ
        (fun z : Space (n + k) => realOrdinaryGraphInput z (B.value z)) y :=
      analyticAt_realOrdinaryGraphInput (B.analytic y hsource)
    exact hfield.comp (f := fun z : Space (n + k) => realOrdinaryGraphInput z (B.value z)) hgraph
  actual := by
    intro y hy
    have hctx : y ∈ C.context.realDomain := by rwa [← V.domain]
    have hG := C.real_subset hctx
    have hroom := I.graph_room G y hG
    exact (V.core.realFunction_identity y hy).trans ((V.real y hy).trans
      ((oldField.core.realFunction_identity _ hroom).symm.trans (oldField.actual _ hroom)))
