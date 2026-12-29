import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.SeriesLeafCopies
import Hilbert16.CleanRoom.Calculus.SolvedCoresCoherence
import Hilbert16.CleanRoom.Calculus.SolvedRegime
/-! # The solved members over the graph of a square

On the graph of a square the atoms of a core pulled by label over any real room of the graph have one germ at two
marks with one path, so the solved members are coherent at every order when marks with one path of the members have one
path of the graph. Every regime of the context, with the unknowns erased, enters the room of the graph on a tail, so
members over a room which holds the room of the graph have a cofinal room and a regime. The terminal sheet of the graph
reads the limiting ordinary solution at every mark, so it has a copy of each representative at every mark. So the solved
members of an old list over the graph give their solved list from the estimates of the members, the columns of the old
answers, the service of the solved chart, one ceiling, the readings of the graph, of the context and of the old members
and their labels.
Source: `02-flags.tex:51–71,467–493`; `03-separation.tex:78–205,1107–1115,1211–1254`;
`04-calculus.tex:90–109,210–241,663–694,905–939,998–1004,1068–1105`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage
open scoped Topology

section Recorded

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {X : CentreScheme F n q}
  {K : SheetRule Tag m n k q} {unique : RecordsUnique P X} {R : PacketRealImplicitRoom S}
  {B : RealOrdinaryBranch R.problem} {L : OrdinaryImplicitLimit P} {products : GraphProductRoom R L.realDomain}
  {real : RealSheetsRecorded S X K R B products}

/-- The terminal sheet of the graph of recorded sheets is the limiting ordinary solution.
Source: `04-calculus.tex:923–925,1074–1075`. -/
theorem recordedGraph_atDepth_last (sign : Bool) :
    (recordedGraph X K unique R B L products real).atDepth sign (Fin.last m) =
      terminalImplicitAtlas (PathLift Tag k) L := by
  change Fin.lastCases (motive := fun _ => LiftedVectorFunction (PathLift Tag k) (n + k) q)
    (terminalImplicitAtlas (PathLift Tag k) L)
    (fun band => coherentBandAtlas (fun a : RecordedIndex S X K sign band => a.sheet) RecordedIndex.mark
      (RecordedIndex.agree unique)) (Fin.last m) = _
  exact Fin.lastCases_last

end Recorded

section Sheet

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- The terminal sheet of the graph has a copy of each representative at every mark.
Source: `04-calculus.tex:923–925,1074–1075`. -/
theorem terminal_copies (sign : Bool) : Series.CopiesAtMarks (G.graph.atDepth sign (Fin.last m)) := by
  rw [show G.graph.atDepth sign (Fin.last m) = terminalImplicitAtlas (PathLift Tag k) L from
    recordedGraph_atDepth_last sign]
  intro _ t
  exact ⟨t, rfl, rfl, rfl⟩

/-- Every atom of a core pulled by label over a real room of the graph has one germ at two marks whose paths name one
path of the graph. Source: `04-calculus.tex:90–109,223–241,905–939,998–1004,1068–1076`. -/
theorem labelCore_pathGerms (D : PullRoom G.graph) {Mark : Type} (path : G.graph.Lift → Mark)
    (named : ∀ t t', path t = path t' → G.markPath t = G.markPath t')
    (C : PacketCore Tag F (n + q) (Fin.append b u)) (Φ : LabelFunctions G.graph C.toPacketAtlas)
    (Ψ : ∀ l, LabelFunctions G.graph (C.backgroundAtlas l))
    (zero : ∀ sign (j l : Fin m), (Ψ l).raw sign ⟨j.castSucc, 0⟩ = (C.backgroundAtlas l).raw sign ⟨j.castSucc, 0⟩)
    (positive : ∀ l, (Ψ l).tree.array.IsPositive)
    (nonnegative : ∀ l sign (j : Fin m) a, a ∈ (Ψ l).tree.children sign j 0 → 0 ≤ a)
    (inside : ∀ y ∈ D.realDomain, realOrdinaryGraphInput y (D.value y) ∈ C.realDomain)
    (marks : ∀ y ∈ D.realDomain, C.realLift (realOrdinaryGraphInput y (D.value y)) = G.graph.erase (D.realLift y)) :
    PathGerms (labelCore G.graph D path C Φ Ψ zero positive nonnegative inside marks) path := by
  intro a t t' y r r' same
  cases a with
  | raw sign α => exact G.labelAtlas_germ Φ sign α r r' (named _ _ same)
  | backgroundRaw l sign α => exact G.labelAtlas_germ (Ψ l) sign α r r' (named _ _ same)
  | background sign j l => exact G.band_germ sign j (C.background sign j l) r r' (named _ _ same)
  | logarithm sign j l => exact G.band_germ sign j (C.logarithm sign j l) r r' (named _ _ same)
  | cutoff c => exact G.central_germ (C.cutoff c) r r'

end SheetGraph

end Sheet

namespace Series

open Hilbert16.CleanRoom.JointGrowth

section Members

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {Xw : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ} (H : SheetGraph Xw L weight)

variable {V : ServedChart S.context} {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ} (A₀ : ListAnswers (V.restrict frameCut) old g)
  {C' : PacketCore H.graph.Lift F n b} (X : SolvedMembers H.graph old C') (V' : ServedChart C')
  (branch : Space (n + k) → Space q)

end Members

end Series

end Hilbert16.CleanRoom
