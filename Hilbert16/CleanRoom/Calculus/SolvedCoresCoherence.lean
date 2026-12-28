import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.LabelSlotChart
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedCoherence
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # Coherence of the solved cores with one global cutoff

The global cutoff has one representative, and the ordinary domains of the items are not read by germs. So the solved cores have
one germ along each path, as the solved slots do, and they are coherent at every order and every plan.
Source: `04-calculus.tex:90–109,223–241,663–694,905–939`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage
open scoped Topology

/-- A global cutoff and other item domains keep one germ along each path. -/
theorem listedCore_pathGerms {L Mark : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {K : PacketCore L F n b}
    {path : L → Mark} (h : PathGerms K path) (tag : L) (direction : Fin (n + k)) (lists : ItemDomainLists m n b) :
    PathGerms (listedCore K tag direction lists) path := by
  intro a t t' y r r' same
  cases a with
  | raw sign α => exact h (.raw sign α) t t' y r r' same
  | backgroundRaw l sign α => exact h (.backgroundRaw l sign α) t t' y r r' same
  | background sign j l => exact h (.background sign j l) t t' y r r' same
  | logarithm sign j l => exact h (.logarithm sign j l) t t' y r r' same
  | cutoff c => exact Filter.EventuallyEq.rfl

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ} (G : SheetGraph X L weight)
  (Q : RealPacketField Tag F (n + q) (Fin.append b u)) (restrict : PacketRestriction S.context Q.core) (clean : Bool)
  (hQ : clean = true → Q.core.tree.array.IsPositive)
  (inside : ∀ y ∈ G.graph.realDomain, realOrdinaryGraphInput y (G.branch.value y) ∈ Q.core.realDomain)

/-- The solved cores with one global cutoff are coherent at every order and every plan. -/
theorem solvedCore_coherence (tag : G.graph.Lift) (direction : Fin (n + k)) (lists : ItemDomainLists m n b) (order : ℕ)
    (plan : ∀ R : PacketRequest m n k b,
      PlannedPacketRequest (listedCore (seriesSlot G.graph G.markPath Q restrict clean hQ inside) tag direction lists) R) :
    PacketCoherence (listedCore (seriesSlot G.graph G.markPath Q restrict clean hQ inside) tag direction lists) order plan :=
  (listedCore_pathGerms (G.labelSlot_pathGerms Q restrict (scalarLabels G.graph Q.core.toPacketAtlas clean hQ)
    (backgroundLabels G.graph Q.core) _ _ _ inside) tag direction lists).coherence
    (fun _ _ same => by have h := congrArg Prod.snd same; exact h) order plan

#print axioms listedCore_pathGerms
#print axioms solvedCore_coherence

end Hilbert16.CleanRoom.Series
