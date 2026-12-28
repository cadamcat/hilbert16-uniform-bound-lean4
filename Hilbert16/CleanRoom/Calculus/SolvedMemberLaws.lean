import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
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
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.CalculatedArrays
import Hilbert16.CleanRoom.Calculus.CoherentBandAtlas
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.GraphProductRoom
import Hilbert16.CleanRoom.Calculus.LabelPull
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.RecordedGraph
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SeriesLabels
import Hilbert16.CleanRoom.Calculus.SeriesLeafCopies
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedCoherence
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedCoresCoherence
import Hilbert16.CleanRoom.Calculus.SolvedList
import Hilbert16.CleanRoom.Calculus.SolvedMarkGerms
import Hilbert16.CleanRoom.Calculus.SolvedMemberReads
import Hilbert16.CleanRoom.Calculus.SolvedRegime
import Hilbert16.CleanRoom.Calculus.TerminalImplicitAtlas
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Store
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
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

set_option autoImplicit false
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

/-- The solved members over the graph are coherent at every order and every plan when marks with one path of the
members have one path of the graph. Source: `04-calculus.tex:223–241,663–694,905–939`. -/
theorem SolvedMembers.coherent_ofSheet (path : ∀ t t', X.path t = X.path t' → H.markPath t = H.markPath t')
    (lists : Fin v → ItemDomainLists m n b) (e : Fin v) (order : ℕ)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (X.atom lists e).core R) :
    PacketCoherence (X.atom lists e).core order plan := by
  have germs : PathGerms (X.core e) X.path :=
    H.labelCore_pathGerms X.room X.path path (old e).core
      (scalarLabels H.graph (old e).core.toPacketAtlas (X.clean e) (X.positive e)) (backgroundLabels H.graph (old e).core)
      (fun sign j l => seriesLabels_zero _ _ H.graph ((old e).core.background_positive l) sign j)
      (fun l => solvedArray_positive _ _ H.graph.ordinary ((old e).core.background_positive l))
      (fun l sign j a h => seriesChildren_nonneg _ _ H.graph.ordinary ((old e).core.background_positive l) sign j a h)
      (X.inside e) (X.marks e)
  exact (listedCore_pathGerms germs X.tag X.direction (lists e)).coherence
    (fun _ _ same => by have h := congrArg Prod.snd same; exact h) order plan

/-- Every regime of the context, with the unknowns erased, is eventually in the room of the solved members when their
room holds the room of the graph. Source: `02-flags.tex:51–71,467–493`; `04-calculus.tex:210–241,675–687,943–953`. -/
theorem SolvedMembers.cofinal_ofSheet (room : H.graph.realDomain ⊆ X.room.realDomain)
    (lists : Fin v → ItemDomainLists m n b) (e : Fin v) : RoomCofinal S.context (X.atom lists e).core :=
  H.roomCofinal_of_room _ room

/-- The solved members have a regime along the erased anchors of the context when their room holds the room of the
graph. Source: `02-flags.tex:192–259`; `04-calculus.tex:210–241,1107–1137`. -/
theorem SolvedMembers.regime_ofSheet (room : H.graph.realDomain ⊆ X.room.realDomain)
    (lists : Fin v → ItemDomainLists m n b) (e : Fin v) : Nonempty (PacketRegimeWitness (X.atom lists e).core) := by
  obtain ⟨_, _, regime, _⟩ := H.regimeAt_of_room (X.atom lists e).core room
  exact ⟨regime⟩

/-- The solved list of an old list from its solved members over the graph of a square. The members' coherence, regime,
cofinal room and terminal marks come from the graph and the leaf labels; the readings come from the readings of the
graph, of the context and of the old members and their labels. The service of the solved chart, where the lead of the
old laws enters, and one ceiling stay premises.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,90–158,210–241,663–694,795–1105`. -/
theorem SolvedMembers.solvedList_ofSheet [NeZero v] {near : Set (ComplexSpace n)} (opened : IsOpen near)
    (contains : (fun j => (b j : ℂ)) ∈ near) {g' : Fin v → PacketRequest m n k b → ℝ} {kept : KeptItems m v}
    (estimates : SolvedEstimates A₀ X V' branch near g' kept) (columns : SolvedColumns A₀ V' branch)
    (shape : ∀ e P Q, P.SameGrowthShape Q → g' e P = g' e Q)
    {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
    (slots : ∀ e, PulledSlot H.graph (raw e) (X.core e))
    (arrays : ∀ e, (raw e).Positive → CalculatedScalar H.graph (raw e) (X.core e))
    (backgrounds : CalculatedBackgrounds H.graph (X.core 0))
    (service : RoomService V' near) (one : OneCeilingRooms V' near) (order : ℕ)
    (background_marks : ∀ l, TerminalMarksFree (C'.backgroundAtlas l))
    (domain : ∀ lists : Fin v → ItemDomainLists m n b, (X.atom lists 0).core.realDomain ⊆ C'.realDomain)
    (path : ∀ t t', X.path t = X.path t' → H.markPath t = H.markPath t')
    (room : H.graph.realDomain ⊆ X.room.realDomain)
    (solved : SolvedReadsAtMarks H.graph V V')
    (context : ReadsAtMarks V.carrier V.mark S.context) (equations : ∀ r, ReadsAtMarks V.carrier V.mark (P.equation r))
    (symbols : FunctionsReadAtMarks V.carrier V.mark (symbolRaws S)) (oldReads : ∀ e, ReadsAtMarks V.carrier V.mark (old e).core)
    (labels : ∀ e, LabelsReadAt H.graph (old e).core
      (scalarLabels H.graph (old e).core.toPacketAtlas (X.clean e) (X.positive e)) (backgroundLabels H.graph (old e).core)) :
    Nonempty (SolvedList H.graph raw) :=
  SolvedMembers.solvedList_ofReads A₀ X V' branch opened contains estimates columns shape slots arrays backgrounds
    service one order background_marks domain H.terminal_copies
    (fun e sign ν => scalarLabels_leaf_copies (old e).core.toPacketAtlas sign H.graph (X.clean e) (X.positive e) ν)
    solved context equations symbols oldReads labels (fun lists e plan => X.coherent_ofSheet H path lists e order plan)
    (fun lists => X.regime_ofSheet H room lists 0) (fun lists => X.cofinal_ofSheet H room lists 0)

end Members

end Series

#print axioms recordedGraph_atDepth_last
#print axioms SheetGraph.terminal_copies
#print axioms SheetGraph.labelCore_pathGerms
#print axioms Series.SolvedMembers.coherent_ofSheet
#print axioms Series.SolvedMembers.cofinal_ofSheet
#print axioms Series.SolvedMembers.regime_ofSheet
#print axioms Series.SolvedMembers.solvedList_ofSheet

end Hilbert16.CleanRoom
