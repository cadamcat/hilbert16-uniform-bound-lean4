import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.CalculatedArrays
import Hilbert16.CleanRoom.Calculus.LabelPull
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.SeriesLabels
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.GraphArrays
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The solved slots with the calculated arrays

On the graph of a regular square, the re-expanded raw functions of an old scalar and of the dependent backgrounds,
pulled back along the sheets of their depths, are a core on every real room of the graph. On the room of the graph it
is a pulled slot. Its array and those of its backgrounds are the ones of the finite coefficient calculation. This
holds for every old scalar which restricts the context, the equations included.
Source: `04-calculus.tex:90–158,210–241,905–1004,1018–1049,1068–1105`. -/

set_option autoImplicit false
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

/-- The solved slot of an old scalar which restricts the context. -/
def seriesSlot : PacketCore G.Lift F n b :=
  seriesCore G (graphPullRoom G) path Q.core clean hQ inside fun y hy => by
    rw [restrict.lift]
    exact (G.real_lift y hy.1 hy.2).symm

/-- It is a pulled slot. Source: `04-calculus.tex:210–241,905–953,1068–1105`. -/
theorem seriesSlot_slot : PulledSlot G Q (seriesSlot G path Q restrict clean hQ inside) :=
  labelCore_slot G path Q restrict (scalarLabels G Q.core.toPacketAtlas clean hQ) (backgroundLabels G Q.core)
    (fun sign j l => seriesLabels_zero _ _ G (Q.core.background_positive l) sign j)
    (fun l => solvedArray_positive _ _ G.ordinary (Q.core.background_positive l))
    (fun l sign j a h => seriesChildren_nonneg _ _ G.ordinary (Q.core.background_positive l) sign j a h) inside
    (solvedArray_zero _ _ G.ordinary) fun sign ν below => solvedArray_leading _ _ G.ordinary sign ν below

/-- Its array is the calculated one. Source: `04-calculus.tex:233–236,1018–1049,1068–1076,1090–1099`. -/
theorem seriesSlot_calculated : CalculatedScalar G Q (seriesSlot G path Q restrict clean hQ inside) := rfl

/-- The arrays of its backgrounds are the calculated ones. Source: `04-calculus.tex:233–236,1068–1076`. -/
theorem seriesSlot_backgrounds : CalculatedBackgrounds G (seriesSlot G path Q restrict clean hQ inside) := fun l _ => by
  change (pureGraphArray (retainedSymbols S.context S.contextData) G.ordinary (Q.core.backgroundAtlas l).tree 0).array = _
  rw [restrict.backgroundAtlas]

/-- The slots of a list share the frame of the graph. -/
theorem seriesSlot_frame (Q' : RealPacketField Tag F (n + q) (Fin.append b u)) (restrict' : PacketRestriction S.context Q'.core)
    (clean' : Bool) (hQ' : clean' = true → Q'.core.tree.array.IsPositive)
    (inside' : ∀ y ∈ G.realDomain, realOrdinaryGraphInput y (B.value y) ∈ Q'.core.realDomain) :
    (seriesSlot G path Q restrict clean hQ inside).backgroundAtlas = (seriesSlot G path Q' restrict' clean' hQ' inside').backgroundAtlas ∧
      (seriesSlot G path Q restrict clean hQ inside).logarithm = (seriesSlot G path Q' restrict' clean' hQ' inside').logarithm := by
  constructor
  · funext l
    have h : Q.core.backgroundAtlas l = Q'.core.backgroundAtlas l := by rw [restrict.backgroundAtlas, restrict'.backgroundAtlas]
    have same (A A' : PacketAtlas Tag F (n + q) (Fin.append b u)) (hA : A.tree.array.IsPositive) (hA' : A'.tree.array.IsPositive)
        (e : A = A') : labelAtlas G (scalarLabels G A true fun _ => hA) = labelAtlas G (scalarLabels G A' true fun _ => hA') := by
      subst e
      rfl
    exact same _ _ (Q.core.background_positive l) (Q'.core.background_positive l) h
  · funext sign j l
    change (G.atDepth sign j.castSucc).pullback G.erase (Q.core.logarithm sign j l) =
      (G.atDepth sign j.castSucc).pullback G.erase (Q'.core.logarithm sign j l)
    rw [restrict.logarithm, restrict'.logarithm]

end Slot

#print axioms seriesCore
#print axioms seriesSlot_slot
#print axioms seriesSlot_calculated
#print axioms seriesSlot_backgrounds
#print axioms seriesSlot_frame

end Hilbert16.CleanRoom.Series
