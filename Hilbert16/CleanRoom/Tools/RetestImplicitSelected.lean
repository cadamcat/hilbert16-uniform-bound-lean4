import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases.ImplicitGraphPacketAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ImplicitTailAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.GraphTailSlot
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Tools.RetestImplicitTailInduction
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The retained arrays of the actual selected implicit graph slots and backgrounds -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D : Endpoint source} (p : Retention E D)
  {TU TW : Type} {q : ℕ} {u : Space q}
  {PU : OrdinaryImplicitProblem TU E.F E.n q E.b u}
  {PW : OrdinaryImplicitProblem TW D.F D.n q D.b u}
  {SU : RealSquarePacketSystem PU} {SW : RealSquarePacketSystem PW}
  {RU : PacketRealImplicitRoom SU} {RW : PacketRealImplicitRoom SW}
  {BU : RealOrdinaryBranch RU.problem} {BW : RealOrdinaryBranch RW.problem}
  {GU : LiftedImplicitGraph SU RU BU} {GW : LiftedImplicitGraph SW RW BW}
  {tailsU : AmbientCoefficientTails SU} {tailsW : AmbientCoefficientTails SW}
  {basisU : OldImplicitTailBasis SU} {basisW : OldImplicitTailBasis SW}
  {LU : OldImplicitTailLibrary SU tailsU basisU} {LW : OldImplicitTailLibrary SW tailsW basisW}
  {old : ImplicitTailAtlases LU GU} {new : ImplicitTailAtlases LW GW}
  (oldPacket : ImplicitGraphPacketAtlases old) (newPacket : ImplicitGraphPacketAtlases new)
  (beforeU : Fin (E.d+1) → RealPacketField TU E.F (E.n+q) (Fin.append E.b u))
  (beforeW : Fin (D.d+1) → RealPacketField TW D.F (D.n+q) (Fin.append D.b u))

/-- The selected graph's scalar trees and background trees are exactly
its basis and background entries. The recursive coefficient rules on
these entries therefore pay both full arrays required by the next step. -/
theorem implicitSeries_of_selectedTailRules
    (afterU : Fin (E.d+1) → PacketCore GU.Lift E.F E.n E.b)
    (afterW : Fin (D.d+1) → PacketCore GW.Lift D.F D.n D.b)
    (treeU : ∀ i, (E.slots i).core.tree = (afterU i).tree)
    (treeW : ∀ i, (D.slots i).core.tree = (afterW i).tree)
    (backgroundU : ∀ l, (E.field.core.backgroundAtlas l).tree = (oldPacket.context.backgroundAtlas l).tree)
    (backgroundW : ∀ l, (D.field.core.backgroundAtlas l).tree = (newPacket.context.backgroundAtlas l).tree)
    (slotsU : ∀ i, Stage.graphSlot oldPacket (beforeU i) (afterU i))
    (slotsW : ∀ i, Stage.graphSlot newPacket (beforeW i) (afterW i))
    (paired : LU.Index → LW.Index → Prop)
    (rules : ∀ i i', paired i i' → ImplicitTailRule p old new paired i i')
    (scalarEntries : ∀ i r r', (basisU.atlas r).tree = (beforeU i).core.tree →
        (basisW.atlas r').tree = (beforeW (p.slot i)).core.tree →
        (basisU.atlas r).raw = (beforeU i).core.raw →
        (basisW.atlas r').raw = (beforeW (p.slot i)).core.raw →
        basisU.start r = 0 → basisW.start r' = 0 →
        paired (LU.basisIndex r) (LW.basisIndex r'))
    (backgroundEntries : ∀ l ∉ range E.F.freeNode, paired (LU.backgroundIndex l) (LW.backgroundIndex (p.node l))) :
    (∀ i, p.arrays i) ∧ p.BackgroundSeries := by
  constructor
  · intro i
    obtain ⟨⟨r,sU,readU,rawU,arrU,_⟩,_⟩ := slotsU i
    obtain ⟨⟨r',sW,readW,rawW,arrW,_⟩,_⟩ := slotsW (p.slot i)
    exact p.arrays_of_implicitTailRules old new i (LU.basisIndex r) (LW.basisIndex r')
      ((treeU i).trans arrU) ((treeW (p.slot i)).trans arrW) paired
      (scalarEntries i r r' readU readW rawU rawW sU sW) rules
  · intro l dep sign
    rw [backgroundU,backgroundW,oldPacket.background_tree,newPacket.background_tree]
    exact p.implicitTailSeries_of_rules old new paired rules _ _ (backgroundEntries l dep) sign

#print axioms implicitSeries_of_selectedTailRules

end Hilbert16.CleanRoom.Retention
