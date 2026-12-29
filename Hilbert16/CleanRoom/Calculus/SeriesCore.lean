import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.CleanRoom.Calculus.SeriesLabels
/-! # The solved slots with the calculated arrays

On the graph of a regular square, the re-expanded raw functions of an old scalar and of the dependent backgrounds,
pulled back along the sheets of their depths, are a core on every real room of the graph. On the room of the graph it
is a pulled slot. Its array and those of its backgrounds are the ones of the finite coefficient calculation. This
holds for every old scalar which restricts the context, the equations included.
Source: `04-calculus.tex:90–158,210–241,905–1004,1018–1049,1068–1105`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage
open Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} (G : LiftedImplicitGraph S R B)

/-- The re-expanded raw functions of an old scalar with the derivative symbols of the context.
Source: `04-calculus.tex:356–402,1018–1105`. -/
def scalarLabels (A : PacketAtlas Tag F (n + q) (Fin.append b u)) (clean : Bool)
    (hA : clean = true → A.tree.array.IsPositive) : LabelFunctions G A :=
  seriesLabels (retainedSymbols S.context S.contextData) A clean hA G

/-- The re-expanded raw functions of the backgrounds of a core. -/
def backgroundLabels (C : PacketCore Tag F (n + q) (Fin.append b u)) (l : Fin m) : LabelFunctions G (C.backgroundAtlas l) :=
  scalarLabels G (C.backgroundAtlas l) true fun _ => C.background_positive l

/-- The core of an old scalar on the solved graph, over a real room of the graph.
Source: `04-calculus.tex:90–158,210–241,905–1004,1018–1105`. -/
def seriesCore (D : PullRoom G) {Mark : Type} (path : G.Lift → Mark) (C : PacketCore Tag F (n + q) (Fin.append b u)) (clean : Bool)
    (hC : clean = true → C.tree.array.IsPositive)
    (inside : ∀ y ∈ D.realDomain, realOrdinaryGraphInput y (D.value y) ∈ C.realDomain)
    (marks : ∀ y ∈ D.realDomain, C.realLift (realOrdinaryGraphInput y (D.value y)) = G.erase (D.realLift y)) :
    PacketCore G.Lift F n b :=
  labelCore G D path C (scalarLabels G C.toPacketAtlas clean hC) (backgroundLabels G C)
    (fun sign j l => seriesLabels_zero _ _ G (C.background_positive l) sign j)
    (fun l => solvedArray_positive _ _ G.ordinary (C.background_positive l))
    (fun l sign j a h => seriesChildren_nonneg _ _ G.ordinary (C.background_positive l) sign j a h) inside marks

section Slot

variable {Mark : Type} (path : G.Lift → Mark) (Q : RealPacketField Tag F (n + q) (Fin.append b u)) (restrict : PacketRestriction S.context Q.core) (clean : Bool)
  (hQ : clean = true → Q.core.tree.array.IsPositive)
  (inside : ∀ y ∈ G.realDomain, realOrdinaryGraphInput y (B.value y) ∈ Q.core.realDomain)

end Slot

end Hilbert16.CleanRoom.Series
