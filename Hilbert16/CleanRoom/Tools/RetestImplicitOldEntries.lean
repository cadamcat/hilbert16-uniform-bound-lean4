import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases.ImplicitGraphPacketAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ImplicitTailAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.ScalarGraphSources
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.GraphTailSlot
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Tools.RetestImplicitOldRules
import Hilbert16.CleanRoom.Tools.RetestImplicitSelected
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The initial independent arrays of actual selected graph entries -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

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
  (π : Space (D.n+q) →L[ℝ] Space (E.n+q)) (base : π (Fin.append D.b u) = Fin.append E.b u)

/-- Independent coefficient comparisons of whole original packet trees. -/
def IndependentArrays (X : PacketTree E.m (E.n+q) (Fin.append E.b u))
    (Y : PacketTree D.m (D.n+q) (Fin.append D.b u)) : Prop :=
  (∀ sign ν, (Y.array sign).coeff (raiseExponent p.node ν) =
    ComplexOrdinaryGerm.pullback π (π.analyticAt _) base ((X.array sign).coeff ν)) ∧
  ∀ sign ν, ν ∉ range (raiseExponent p.node) → (Y.array sign).coeff ν = 0

/-- At the original root, matching actual trees give aligned old
library entries with the retained independent arrays. -/
theorem oldTailPaired_of_root_trees (i : LU.Index) (i' : LW.Index)
    (startU : LU.start i = 0) (startW : LW.start i' = 0)
    (X : PacketTree E.m (E.n+q) (Fin.append E.b u))
    (Y : PacketTree D.m (D.n+q) (Fin.append D.b u))
    (readU : (LU.atlas i).tree = X) (readW : (LW.atlas i').tree = Y)
    (arrays : p.IndependentArrays π base X Y) : p.OldTailPaired LU LW π base i i' := by
  constructor
  · intro j
    rw [startU,startW]
    simp
  · unfold OldTailArrays
    rw [readU,readW]
    exact arrays

/-- The selected graph's full scalar and background arrays follow
from the independent-input coefficient rules together with the old
scalar and background arrays and the limiting analytic square. -/
theorem implicitSeries_of_old_rules (oldPacket : ImplicitGraphPacketAtlases old)
    (newPacket : ImplicitGraphPacketAtlases new)
    (beforeU : Fin (E.d+1) → RealPacketField TU E.F (E.n+q) (Fin.append E.b u))
    (beforeW : Fin (D.d+1) → RealPacketField TW D.F (D.n+q) (Fin.append D.b u))
    (afterU : Fin (E.d+1) → PacketCore GU.Lift E.F E.n E.b)
    (afterW : Fin (D.d+1) → PacketCore GW.Lift D.F D.n D.b)
    (treeU : ∀ i, (E.slots i).core.tree = (afterU i).tree)
    (treeW : ∀ i, (D.slots i).core.tree = (afterW i).tree)
    (backgroundU : ∀ l, (E.field.core.backgroundAtlas l).tree = (oldPacket.context.backgroundAtlas l).tree)
    (backgroundW : ∀ l, (D.field.core.backgroundAtlas l).tree = (newPacket.context.backgroundAtlas l).tree)
    (slotsU : ∀ i, Stage.graphSlot oldPacket (beforeU i) (afterU i))
    (slotsW : ∀ i, Stage.graphSlot newPacket (beforeW i) (afterW i))
    (commute : π ∘ GW.ordinary.realInput =ᶠ[𝓝 D.b]
      GU.ordinary.realInput ∘ coordinateSelector (𝕜 := ℝ) p.ordinary)
    (retained : p.OldTailRetainedRule LU LW π base) (inserted : p.OldTailInsertedRule LU LW π base)
    (zero : LW.ZeroRule)
    (scalarArrays : ∀ i, p.IndependentArrays π base (beforeU i).core.tree (beforeW (p.slot i)).core.tree)
    (backgroundArrays : ∀ l ∉ range E.F.freeNode,
      p.IndependentArrays π base (SU.context.backgroundAtlas l).tree (SW.context.backgroundAtlas (p.node l)).tree) :
    (∀ i, p.arrays i) ∧ p.BackgroundSeries := by
  apply p.implicitSeries_of_selectedTailRules oldPacket newPacket beforeU beforeW afterU afterW
    treeU treeW backgroundU backgroundW slotsU slotsW (p.OldTailPaired LU LW π base)
    (p.implicitTailRule_of_old_rules LU LW π base old new commute retained inserted zero)
  · intro i r r' readU readW _ _ startU startW
    exact p.oldTailPaired_of_root_trees π base (LU.basisIndex r) (LW.basisIndex r')
      ((LU.basis_start r).trans startU) ((LW.basis_start r').trans startW)
      (beforeU i).core.tree (beforeW (p.slot i)).core.tree
      ((LaterTailAtlas.tree_of_heq (LU.basis_start r) (LU.basis_atlas r)).trans readU)
      ((LaterTailAtlas.tree_of_heq (LW.basis_start r') (LW.basis_atlas r')).trans readW) (scalarArrays i)
  · intro l dep
    exact p.oldTailPaired_of_root_trees π base (LU.backgroundIndex l) (LW.backgroundIndex (p.node l))
      (LU.background_start l) (LW.background_start (p.node l))
      (SU.context.backgroundAtlas l).tree (SW.context.backgroundAtlas (p.node l)).tree
      (LaterTailAtlas.tree_of_heq (LU.background_start l) (LU.background_atlas l))
      (LaterTailAtlas.tree_of_heq (LW.background_start (p.node l)) (LW.background_atlas (p.node l))) (backgroundArrays l dep)

#print axioms oldTailPaired_of_root_trees
#print axioms implicitSeries_of_old_rules

end Hilbert16.CleanRoom.Retention
