import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RootRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedList
import Hilbert16.CleanRoom.Calculus.SolvedMarkGerms
import Hilbert16.CleanRoom.Calculus.SolvedMembersOfGraph
import Hilbert16.CleanRoom.Calculus.SolvedSlotCore
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrictRefl
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The served chart of the solved first slot

A served chart reads its core only through the backgrounds, the logarithms and, on the real room of the core, the real
lift. The solved slot of an old scalar and its plain pulled slot have the same, so every served chart of the plain slot
is one of the solved slot, with the same chart, marks, order and power; its service with one neighbourhood and its rooms
below one ceiling are those of the plain slot. So the solved list of a listed old list asks, of the solved chart, only a
served chart of the plain first slot, its service with one neighbourhood and its rooms below one ceiling.
Source: `04-calculus.tex:34–77,95–127,210–241,663–694,905–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth

section Transfer

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C D : PacketCore T F n b}

/-- A served chart of a core is one of every core with its backgrounds and logarithms and, on its real room, its real
lift. Source: `04-calculus.tex:46–77,95–127,223–241`. -/
def ServedChart.ofFrame (V : ServedChart C) (background : D.background = C.background)
    (logarithm : D.logarithm = C.logarithm) (inside : D.realDomain ⊆ C.realDomain)
    (lift : ∀ x ∈ D.realDomain, D.realLift x = C.realLift x) : ServedChart D where
  chart := V.chart
  background := V.background.trans background.symm
  logarithm := V.logarithm.trans logarithm.symm
  lift x here := (V.lift x (inside here)).trans (lift x here).symm
  level := V.level
  level_nonneg := V.level_nonneg
  region := V.region
  slow := V.slow
  served := V.served
  mark := V.mark
  order := V.order
  power := V.power
  room := V.room
  serves_at_power := V.serves_at_power
  first_mark := V.first_mark

variable (V : ServedChart C) (background : D.background = C.background) (logarithm : D.logarithm = C.logarithm)
  (inside : D.realDomain ⊆ C.realDomain) (lift : ∀ x ∈ D.realDomain, D.realLift x = C.realLift x)

/-- The service of a served chart with one neighbourhood passes to the core with its frame. -/
theorem ServedChart.ofFrame_service {near : Set (ComplexSpace n)} (service : RoomService V near) :
    RoomService (ServedChart.ofFrame V background logarithm inside lift) near :=
  ⟨service.neighbourhood, service.slow, service.rooms⟩

/-- The rooms of a served chart below one ceiling pass to the core with its frame. -/
theorem ServedChart.ofFrame_one {near : Set (ComplexSpace n)} (one : OneCeilingRooms V near) :
    OneCeilingRooms (ServedChart.ofFrame V background logarithm inside lift) near := one

end Transfer

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}

/-- The real graph inputs of a graph lie in the real room of the context. -/
theorem graph_contextRoom {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}
    (G : LiftedImplicitGraph S R B) {y : Space (n + k)} (hy : y ∈ G.realDomain) :
    realOrdinaryGraphInput y (B.value y) ∈ S.context.realDomain :=
  R.context_room y (G.source_room y hy.1 hy.2) _ (R.root_room B (G.source_room y hy.1 hy.2))

/-- The real graph inputs lie in the real room of every member of a listed list. -/
theorem insideOfListed {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} (G : LiftedImplicitGraph S R B)
    {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)} {V : ServedChart S.context}
    {near₀ : Set (ComplexSpace (n + q))} {order₀ : ℕ} (listed : ListedOn V near₀ order₀ fun e => (raw e).core) :
    ∀ e, ∀ y ∈ G.realDomain, realOrdinaryGraphInput y (B.value y) ∈ (raw e).core.realDomain := by
  obtain ⟨t, Y, index, same, room, -⟩ := listed
  intro e y hy
  have h : (Y (index e)).core = (raw e).core := same e
  rw [← h]
  exact room (index e) (graph_contextRoom G hy)

variable {W : WideChart S.context} {Xw : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  (H : SheetGraph Xw L weight)

/-- A served chart of the plain first slot is one of the solved first slot, with the same chart and marks.
Source: `04-calculus.tex:46–77,95–127,210–241,905–1004`. -/
def memberChart [NeZero v] {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
    (frame : ∀ e, FrameOf S.context (raw e).core) (clean : Fin v → Bool)
    (positive : ∀ e, clean e = true → (raw e).core.tree.array.IsPositive)
    (inside : ∀ e, ∀ y ∈ H.graph.realDomain, realOrdinaryGraphInput y (H.branch.value y) ∈ (raw e).core.realDomain)
    (restrict : PacketRestriction S.context (raw 0).core) (V₀ : ServedChart (H.slotCore (raw 0) restrict (inside 0))) :
    ServedChart (memberSlot H frame clean positive inside 0) :=
  ServedChart.ofFrame V₀ rfl rfl subset_rfl fun _ _ => rfl

/-- **The solved list of a listed old list over the served chart of the plain first slot.** Of the solved chart the
solved list asks a served chart of the plain first slot of the graph, its service with one neighbourhood (where the
lead enters) and its rooms below one ceiling; the estimates and the columns of the answers, the readings of the graph
and the owning symbols read at the old marks stay premises; the list carries the equations.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,90–158,210–241,663–694,795–1105`. -/
theorem solvedList_ofSlots [NeZero v] {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
    {V : ServedChart S.context} {near₀ : Set (ComplexSpace (n + q))} {order₀ : ℕ}
    (listed : ListedOn V near₀ order₀ fun e => (raw e).core) (restrict : PacketRestriction S.context (raw 0).core)
    (carries : CarriesEquations P raw) (clean : Fin v → Bool) (positive : ∀ e, clean e = true → (raw e).core.tree.array.IsPositive)
    (inside : ∀ e, ∀ y ∈ H.graph.realDomain, realOrdinaryGraphInput y (H.branch.value y) ∈ (raw e).core.realDomain)
    (tag : H.graph.Lift) (direction : Fin (n + k)) (V₀ : ServedChart (H.slotCore (raw 0) restrict (inside 0)))
    (branch : Space (n + k) → Space q) {near : Set (ComplexSpace n)} (opened : IsOpen near)
    (contains : (fun j => (b j : ℂ)) ∈ near)
    (estimates : ∀ (g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ)
      (A₀ : ListAnswers V (fun e => (frameOfListed listed e).atom) g), ∃ (g' : Fin v → PacketRequest m n k b → ℝ)
        (kept : KeptItems m v), SolvedEstimates (frameCut := PacketRestriction.refl S.context) A₀ (graphMembers H (frameOfListed listed) clean positive inside tag
          direction) (memberChart H (frameOfListed listed) clean positive inside restrict V₀) branch near g' kept)
    (columns : ∀ (g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ)
      (A₀ : ListAnswers V (fun e => (frameOfListed listed e).atom) g),
        SolvedColumns (frameCut := PacketRestriction.refl S.context) A₀ (memberChart H (frameOfListed listed) clean positive inside restrict V₀) branch)
    (service : RoomService V₀ near) (one : OneCeilingRooms V₀ near) (order : ℕ)
    (solved : SolvedReadsAtMarks H.graph V (memberChart H (frameOfListed listed) clean positive inside restrict V₀))
    (symbols : FunctionsReadAtMarks V.carrier V.mark (symbolRaws S)) :
    Nonempty (SolvedList H.graph raw) :=
  solvedList_ofListed H listed carries clean positive inside tag direction
    (memberChart H (frameOfListed listed) clean positive inside restrict V₀) branch opened contains estimates columns
    (ServedChart.ofFrame_service (D := memberSlot H (frameOfListed listed) clean positive inside 0) V₀ rfl rfl subset_rfl
      (fun _ _ => rfl) service)
    (ServedChart.ofFrame_one (D := memberSlot H (frameOfListed listed) clean positive inside 0) V₀ rfl rfl subset_rfl
      (fun _ _ => rfl) one) order solved symbols

#print axioms ServedChart.ofFrame
#print axioms ServedChart.ofFrame_service
#print axioms ServedChart.ofFrame_one
#print axioms graph_contextRoom
#print axioms insideOfListed
#print axioms memberChart
#print axioms solvedList_ofSlots

end Hilbert16.CleanRoom.Series
