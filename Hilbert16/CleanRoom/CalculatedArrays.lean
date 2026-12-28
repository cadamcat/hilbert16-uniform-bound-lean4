import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.GraphArrays
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The coefficient rules of a regular solution

The conclusion of the calculus performs every formal operation by finite
coefficient rules, and these commute with the regular implicit solution. For
one solution the rule says which coefficient arrays its outputs have.
Source: `04-calculus.tex:233–236,1018–1049,1068–1076,1090–1099`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Hilbert16.CleanRoom.Stage

open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.RetestCompatibility.DerivativePassive

section Graph

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch R.problem}

/-- The coefficient array of one pulled back scalar is that of the unique
finite calculation on its old tree.
Source: `04-calculus.tex:233–236,1018–1049,1068–1076,1090–1099`. -/
def CalculatedScalar (graph : LiftedImplicitGraph S R branch)
    (Q : RealPacketField Tag F (n + q) (Fin.append b u)) (Z : PacketCore graph.Lift F n b) : Prop :=
  Z.tree.array =
    (pureGraphArray (retainedSymbols S.context S.contextData) graph.ordinary Q.core.tree 0).array

/-- The coefficient arrays of the substituted dependent backgrounds are
those of the same calculation.
Source: `04-calculus.tex:233–236,1018–1049,1068–1076,1090–1099`. -/
def CalculatedBackgrounds (graph : LiftedImplicitGraph S R branch)
    (Z : PacketCore graph.Lift F n b) : Prop :=
  ∀ l ∉ range F.freeNode, (Z.backgroundAtlas l).tree.array =
    (pureGraphArray (retainedSymbols S.context S.contextData) graph.ordinary
      (S.context.backgroundAtlas l).tree 0).array

end Graph

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d+1) → RealPacketField Tag F (n+q) (Fin.append b u)}
  {indices : Fin q → Fin (d+1)} {ready : SolverReady Y} {reg : Regular Y indices}

/-- On one graph the arrays of the solved scalars and of the substituted
dependent backgrounds are those of the unique finite coefficient calculation.
Source: `04-calculus.tex:233–236,1018–1049,1068–1076,1090–1099`. -/
def CalculatedOn {room : PacketRealImplicitRoom (system Y indices ready reg)}
    {branch : RealOrdinaryBranch room.problem}
    (graph : LiftedImplicitGraph (system Y indices ready reg) room branch)
    (Z : Fin (d+1) → PacketCore graph.Lift F n b) : Prop :=
  (∀ i, CalculatedScalar graph (Y i) (Z i)) ∧ CalculatedBackgrounds graph (Z 0)

/-- The solution keeps the calculated coefficients of its own graph. The
calculus states this for its regular implicit solution.
Source: `04-calculus.tex:233–236,1018–1049,1068–1076,1090–1099`. -/
def Solution.CalculatedArrays (J : Solution Y indices ready reg) : Prop :=
  CalculatedOn J.2.2.1 J.2.2.2.val

#print axioms CalculatedOn
#print axioms Solution.CalculatedArrays

end Hilbert16.CleanRoom.Stage
