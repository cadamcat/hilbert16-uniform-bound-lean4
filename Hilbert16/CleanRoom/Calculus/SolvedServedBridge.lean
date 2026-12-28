import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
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
import Hilbert16.CleanRoom.Calculus.AngularChartLaw
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedList
import Hilbert16.CleanRoom.Calculus.SolvedMarkGerms
import Hilbert16.CleanRoom.Calculus.SolvedMembersOfGraph
import Hilbert16.CleanRoom.Calculus.SolvedSlotCharts
import Hilbert16.CleanRoom.Calculus.SolvedSlotCore
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrictRefl
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The solve of a square over served charts

A square over a served chart of its context, with a list carrying its equations and its context, is solved on one sheet
graph with a comparison graph; every old list listed over the same chart whose first member restricts the context then
has a solved list on that graph. Of the solved list the graph gives the slots, the old law gives the answers and the
readings at the marks, and the graph inputs lie in every listed member. What remains is named: a served chart of the
plain first slot with its service in one neighbourhood, where the lead enters, and its rooms below one ceiling of the
angles; the estimates and the columns of the old answers; the readings of the graph at the marks; the owning symbols
read at the old marks. The equations are read at the marks with the list which carries them, and
the trees of the solved members are pruned at their zero prefixes.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,90–158,210–241,663–694,795–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {Xw : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- What the solved list of a listed old list asks over a sheet graph beside the law of the old list: a served chart of
the plain first slot with its service in ONE neighbourhood (the lead, row 6) and its rooms below ONE ceiling of the
angles there; the estimates and the columns of the old answers; the readings of the graph at the marks; the owning
symbols read at the old marks.
Source: `04-calculus.tex:34–77,90–158,210–241,663–694,795–1105`. -/
def SolvedListInputs (H : SheetGraph Xw L weight) [NeZero v]
    {old : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)} {V : ServedChart S.context}
    {near₀ : Set (ComplexSpace (n + q))} {order₀ : ℕ} (restrict : PacketRestriction S.context (old 0).core)
    (listed : ListedOn V near₀ order₀ fun e => (old e).core) : Prop :=
  ∃ (V₀ : ServedChart (H.slotCore (old 0) restrict (insideOfListed H.graph listed 0))) (near : Set (ComplexSpace n))
    (clean : Fin v → Bool) (positive : ∀ e, clean e = true → (old e).core.tree.array.IsPositive)
    (tag : H.graph.Lift) (direction : Fin (n + k)) (branch : Space (n + k) → Space q),
    IsOpen near ∧ (fun j => (b j : ℂ)) ∈ near ∧ RoomService V₀ near ∧ OneCeilingRooms V₀ near ∧
    (∀ (g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ)
      (A₀ : ListAnswers V (fun e => (frameOfListed listed e).atom) g), ∃ (g' : Fin v → PacketRequest m n k b → ℝ)
        (kept : KeptItems m v), SolvedEstimates (frameCut := PacketRestriction.refl S.context) A₀ (graphMembers H (frameOfListed listed) clean positive
          (insideOfListed H.graph listed) tag direction) (memberChart H (frameOfListed listed) clean positive
          (insideOfListed H.graph listed) restrict V₀) branch near g' kept) ∧
    (∀ (g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ)
      (A₀ : ListAnswers V (fun e => (frameOfListed listed e).atom) g), SolvedColumns (frameCut := PacketRestriction.refl S.context) A₀
        (memberChart H (frameOfListed listed) clean positive (insideOfListed H.graph listed) restrict V₀) branch) ∧
    SolvedReadsAtMarks H.graph V (memberChart H (frameOfListed listed) clean positive (insideOfListed H.graph listed)
      restrict V₀) ∧
    FunctionsReadAtMarks V.carrier V.mark (symbolRaws S)

/-- A listed old list whose first member restricts the context and which carries the equations has a solved list on a
sheet graph with its inputs.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,90–158,210–241,663–694,795–1105`. -/
theorem solvedList_ofInputs (H : SheetGraph Xw L weight) [NeZero v]
    {old : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)} {V : ServedChart S.context}
    {near₀ : Set (ComplexSpace (n + q))} {order₀ : ℕ} (restrict : PacketRestriction S.context (old 0).core)
    (listed : ListedOn V near₀ order₀ fun e => (old e).core) (carries : CarriesEquations P old)
    (inputs : SolvedListInputs H restrict listed) :
    Nonempty (SolvedList H.graph old) := by
  obtain ⟨V₀, near, clean, positive, tag, direction, branch, opened, contains, service, one, estimates, columns, solved,
    symbols⟩ := inputs
  exact solvedList_ofSlots H listed restrict carries clean positive (insideOfListed H.graph listed) tag direction V₀
    branch opened contains estimates columns service one 0 solved symbols

/-- The solved list of an old list over the chart of the context restricted to the frame of its first member, on a
sheet graph. The members of such a list have the room of that frame, which may be smaller than the room of the context;
the solve reads them on the room of the graph cut to a product of a ball about the germ and a far free region, on which
the graph inputs lie in the room of the list (`branch_close`). Named here; its producer is the solve of the members
over a restricted frame.
Source: `04-calculus.tex:210–241,623–652,663–694,795–1105`. -/
def RestrictedSolvedList (H : SheetGraph Xw L weight) [NeZero v]
    {old : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)} {V : ServedChart S.context}
    {near₀ : Set (ComplexSpace (n + q))} {order₀ : ℕ} (restrict : PacketRestriction S.context (old 0).core)
    (_listed : ListedOn (V.restrict restrict) near₀ order₀ fun e => (old e).core) : Prop :=
  Nonempty (SolvedList H.graph old)

/-- **The solve of a square over served charts.** When, over every served chart of the context with rooms below one
ceiling and every list carrying the equations and the context listed over it, there is a sheet graph with a comparison
graph on which every old list whose first member restricts the context, listed over the chart restricted to that
member, has its solved list, the square solves its served lists. Source: `04-calculus.tex:210–241,663–673,795–1105`. -/
theorem solvesServedLists_of (S : RealSquarePacketSystem P)
    (graph : ∀ (V : ServedChart S.context) (near : Set (ComplexSpace (n + q))) (order : ℕ), OneCeilingRooms V near →
      ∀ (s₀ : ℕ) [NeZero s₀] (equations : Fin s₀ → RealPacketField Tag F (n + q) (Fin.append b u)),
        PacketRestriction S.context (equations 0).core → CarriesEquations P equations → CarriesContext S equations →
        (∀ e, (equations e).core.tree.array.IsPositive → AngularRoomLaw V (equations e).core) →
        ListedOn V near order (fun i => (equations i).core) →
        ∃ (W : WideChart S.context) (Xw : WideSquare S W) (L : OrdinaryImplicitLimit P) (weight : ℝ)
          (H : SheetGraph Xw L weight), ComparisonGraph H.graph ∧
          ∀ (s : ℕ) [NeZero s] (old : Fin s → RealPacketField Tag F (n + q) (Fin.append b u))
            (restrict : PacketRestriction S.context (old 0).core), CarriesEquations P old → CarriesContext S old →
            (∀ e, (old e).core.tree.array.IsPositive → AngularRoomLaw (V.restrict restrict) (old e).core) →
            ∀ listed : ListedOn (V.restrict restrict) near order (fun i => (old i).core),
              RestrictedSolvedList H restrict listed) :
    SolvesServedLists S := by
  intro V near order one s₀ _ equations restrict₀ carriesE carriesC laws listed₀
  obtain ⟨W, Xw, L, weight, H, comparison, inputs⟩ :=
    graph V near order one s₀ equations restrict₀ carriesE carriesC laws listed₀
  refine ⟨_, _, H.graph, comparison, ?_⟩
  intro s _ old restrict carriesE' carriesC' laws' listed
  exact inputs s old restrict carriesE' carriesC' laws' listed

#print axioms solvedList_ofInputs
#print axioms solvesServedLists_of
#print axioms RestrictedSolvedList

end Hilbert16.CleanRoom.Series
