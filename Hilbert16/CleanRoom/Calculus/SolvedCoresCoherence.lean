import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.CleanRoom.Calculus.LabelPull
import Hilbert16.CleanRoom.Calculus.SolvedCoherence
import Hilbert16.CleanRoom.Calculus.SolvedCores
/-! # Coherence of the solved cores with one global cutoff

The global cutoff has one representative, and the ordinary domains of the items are not read by germs. So the solved cores have
one germ along each path, as the solved slots do, and they are coherent at every order and every plan.
Source: `04-calculus.tex:90–109,223–241,663–694,905–939`. -/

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

end Hilbert16.CleanRoom.Series
