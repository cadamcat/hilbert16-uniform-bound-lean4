import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases.ImplicitGraphPacketAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketData
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ImplicitTailAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.ScalarGraphPackets.RealField
import Hilbert16.Blueprint.FlagCalculus.ScalarGraphPacketsData
import Hilbert16.Blueprint.FlagCalculus.ScalarGraphSources
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
/-!
# The retained construction of a scalar on a regular implicit graph

The construction keeps the original full scalar, the square equation,
the selected branch and its packet atlases, and the complete output field.
Source: 04-calculus.tex:943–1105; 05-elimination.tex:264–268,310–332.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RetestCompatibility

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The literal scalar substitution on the selected regular graph. The
output identity retains its core, full datum, path supply and real field;
the input presentation uses the original scalar's full datum. Sources for
the scalar and equations are supplied recursively by the recipe containing
this step, rather than inferred from its value formula.
Source: 04-calculus.tex:943–1105; 05-elimination.tex:264–268,319–332. -/
structure ImplicitScalarConstruction {OldTag Tag : Type} {m n k q : ℕ}
    {F : FlagSignature m k} {b : Space n} {root : Space q}
    (oldField : RealPacketField OldTag F (n + q) (Fin.append b root))
    (field : RealPacketField Tag F n b) where
  problem : OrdinaryImplicitProblem OldTag F n q b root
  system : RealSquarePacketSystem problem
  room : PacketRealImplicitRoom system
  branch : RealOrdinaryBranch room.problem
  tails : AmbientCoefficientTails system
  basis : OldImplicitTailBasis system
  library : OldImplicitTailLibrary system tails basis
  graph : LiftedImplicitGraph system room branch
  atlases : ImplicitTailAtlases library graph
  packets : ImplicitGraphPacketAtlases atlases
  graphData : ImplicitGraphPacketData packets
  presentation : OldScalarGraphPresentation system room branch basis oldField.core
  old_data : HEq presentation.data oldField.data
  scalar : ImplicitScalarPacket presentation packets graphData
  /-- The output's tag type is that of the lifted graph, so that the output
  identity below identifies typed fields. Source: 04-calculus.tex:1068–1105. -/
  tag_identity : Tag = graph.Lift
  field_identity : HEq field (ImplicitScalarPacket.realField (oldField := oldField) scalar)
  /-- The solve keeps the strict positive background transition of the old context:
  when zero is a child of every old background tree at every zero prefix, it is a child
  of every new one. Source: `04-calculus.tex:141–150,1073–1074`. -/
  background_transition :
    (∀ l sign (j : Fin m), (0 : ℝ) ∈ (system.context.backgroundAtlas l).tree.children sign j 0) →
      ∀ l sign (j : Fin m), (0 : ℝ) ∈ (packets.context.backgroundAtlas l).tree.children sign j 0

/-- At the actual scalar constructor, its retained construction is literal.
No inverse-existence statement or new packet choice is used.
Source: 04-calculus.tex:1068–1105; 05-elimination.tex:319–332. -/
def implicitScalarConstruction {OldTag : Type} {m n k q : ℕ}
    {F : FlagSignature m k} {b : Space n} {root : Space q}
    {problem : OrdinaryImplicitProblem OldTag F n q b root}
    {system : RealSquarePacketSystem problem} {room : PacketRealImplicitRoom system}
    {branch : RealOrdinaryBranch room.problem} {tails : AmbientCoefficientTails system}
    {basis : OldImplicitTailBasis system} {library : OldImplicitTailLibrary system tails basis}
    {graph : LiftedImplicitGraph system room branch} {atlases : ImplicitTailAtlases library graph}
    {packets : ImplicitGraphPacketAtlases atlases} {graphData : ImplicitGraphPacketData packets}
    {oldField : RealPacketField OldTag F (n + q) (Fin.append b root)}
    {presentation : OldScalarGraphPresentation system room branch basis oldField.core}
    (old_data : HEq presentation.data oldField.data)
    (scalar : ImplicitScalarPacket presentation packets graphData)
    (background_transition :
      (∀ l sign (j : Fin m), (0 : ℝ) ∈ (system.context.backgroundAtlas l).tree.children sign j 0) →
        ∀ l sign (j : Fin m), (0 : ℝ) ∈ (packets.context.backgroundAtlas l).tree.children sign j 0) :
    ImplicitScalarConstruction oldField (ImplicitScalarPacket.realField (oldField := oldField) scalar) where
  problem := problem
  system := system
  room := room
  branch := branch
  tails := tails
  basis := basis
  library := library
  graph := graph
  atlases := atlases
  packets := packets
  graphData := graphData
  presentation := presentation
  old_data := old_data
  scalar := scalar
  tag_identity := rfl
  field_identity := HEq.rfl
  background_transition := background_transition

end Hilbert16.RetestCompatibility
