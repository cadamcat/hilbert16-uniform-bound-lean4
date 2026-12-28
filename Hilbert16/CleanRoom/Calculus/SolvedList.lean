import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.CalculatedArrays
import Hilbert16.CleanRoom.Calculus.AngularChartLaw
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.ListLaw
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.OldList
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RawSolve
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
import Hilbert16.CleanRoom.Tools.JointLawListRecut
/-! # The solved list of a regular square and its parts

A regular square of a history is solved in independent parts. The comparison graph is there. The scalars of
an old list are read on it with their arrays, and the new list has the estimates of its served requests as
soon as the old list has them. A list with these estimates over a wide frame has a joint law. Together they
give the solution with all old raw expressions.
Source: `04-calculus.tex:34–77,210–241,663–673,943–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination

namespace JointGrowth

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The answered requests of a list over a served chart, with growth constants which depend on the shape of the smaller
request alone: the answered clause of the law of a finite list.
Source: `03-separation.tex:91–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,95–134,407–429,1068–1105`. -/
def AnsweredLaw {C : PacketCore Tag F n b} (V : ServedChart C) (Y : Fin s → FrameAtom C) : Prop :=
  ∃ G : Fin s → PacketRequest m n k b → ℝ, (∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) ∧
    Nonempty (ListAnswers V Y G)

/-- The visible cores select members of one list with answered requests, as in `Listed`.
Source: `04-calculus.tex:34–77,223–241`. -/
def ServedList (C : PacketCore Tag F n b) (X : Fin s → PacketCore Tag F n b) : Prop :=
  ∃ (t : ℕ) (Y : Fin t → FrameAtom C) (index : Fin s → Fin t),
    (∀ e, (Y (index e)).core = X e) ∧
      (∀ e, C.realDomain ⊆ (Y e).core.realDomain) ∧ ∃ V : ServedChart C, AnsweredLaw V Y

/-- The visible cores select members of one list with answered requests over a given served chart of the frame.
Source: `04-calculus.tex:34–77,210–231`. -/
def ServedListOn {C : PacketCore Tag F n b} (V : ServedChart C) (X : Fin s → PacketCore Tag F n b) : Prop :=
  ∃ (t : ℕ) (Y : Fin t → FrameAtom C) (index : Fin s → Fin t),
    (∀ e, (Y (index e)).core = X e) ∧ (∀ e, C.realDomain ⊆ (Y e).core.realDomain) ∧ AnsweredLaw V Y

/-- Members of a list with the law of a finite list select members of one list with answered requests. -/
theorem ListedOn.servedListOn {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)} {order : ℕ}
    {X : Fin s → PacketCore Tag F n b} (h : ListedOn V near order X) : ServedListOn V X := by
  obtain ⟨t, Y, index, same, inside, law⟩ := h
  exact ⟨t, Y, index, same, inside, law.answered⟩

/-- One coherence order serves every member of a list at every plan.
Source: `04-calculus.tex:95–99,223–232,927–939`. -/
def ListCoherent (X : Fin s → PacketCore Tag F n b) (order : ℕ) : Prop :=
  ∀ e, ∀ plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (X e) R, PacketCoherence (X e) order plan

/-- Members of a list with the law of a finite list have one coherence order. -/
theorem ListedOn.coherent {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)} {order : ℕ}
    {X : Fin s → PacketCore Tag F n b} (h : ListedOn V near order X) : ListCoherent X order := by
  obtain ⟨t, Y, index, same, -, law⟩ := h
  intro e
  rw [← same e]
  exact law.coherent (index e)

/-- One order for a list gives every member its coherence. -/
theorem ListCoherent.coherent {X : Fin s → PacketCore Tag F n b} {order : ℕ} (h : ListCoherent X order) (e : Fin s) :
    Coherent (X e) :=
  ⟨order, h e⟩

/-- A finite list with answered requests over a wide frame has a joint law. Its histories run through the
served families of the frame.
Source: `02-flags.tex:33–71,288–350,581–697`; `03-separation.tex:78–112,1131–1166,1211–1299,1335–1381`;
`04-calculus.tex:34–77,95–127,223–241,494–537,704–794`. -/
def JointLawOfServed : Prop :=
  ∀ {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (V : ServedChart C) (Y : Fin s → FrameAtom C), Nonempty (PacketRegimeWitness C) →
    (∀ e, C.realDomain ⊆ (Y e).core.realDomain) → (∀ e, Coherent (Y e).core) → AnsweredLaw V Y → JointLaw C Y

/-- The law of a list holds for every recut of the list with a nonempty free room and a regime of the recut frame,
over the recut chart. Source: `04-calculus.tex:34–77,223–241,623–652`. -/
theorem ListedLaw.recuts {v : ℕ} {C : PacketCore Tag F n b} {Y : Fin v → FrameAtom C} (h : ListedLaw C Y) :
    RecutsListed C Y := by
  intro U X context inside nonempty regime
  obtain ⟨V, near, order, law, one, -, c₀, core⟩ := h
  have same : ∀ (K : PacketCore Tag F n b) (hK : Inside K U X), K = C →
      Hilbert16.CleanRoom.recut K U X hK = Hilbert16.CleanRoom.recut C U X context := by
    intro K hK h
    subst h
    rfl
  exact ⟨V.recut context, near, order, law.recut context inside nonempty, one, regime, c₀, same _ (inside c₀) core⟩

end JointGrowth

section Solved

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch R.problem}

/-- A finite old list read on one graph: the pulled back scalars with one frame and with the calculated
arrays, and the law of the finite list of them over a served chart of their frame whose rooms are served below one
ceiling of the angles: the service, the coherence order and the answered requests.
Source: `04-calculus.tex:210–241,663–673,943–1105`. -/
structure SolvedList (G : LiftedImplicitGraph S R branch) {s : ℕ} [NeZero s]
    (old : Fin s → RealPacketField Tag F (n + q) (Fin.append b u)) where
  core : Fin s → PacketCore G.Lift F n b
  slots : ∀ i, Stage.PulledSlot G (old i) (core i)
  atlas : ∀ i, (core i).backgroundAtlas = (core 0).backgroundAtlas
  background : ∀ i, (core i).background = (core 0).background
  logarithm : ∀ i, (core i).logarithm = (core 0).logarithm
  domain : ∀ i, (core i).realDomain = (core 0).realDomain
  free : ∀ i, (core i).freeDomain = (core 0).freeDomain
  regime : Nonempty (PacketRegimeWitness (core 0))
  arrays : ∀ i, (old i).Positive → Stage.CalculatedScalar G (old i) (core i)
  backgrounds : Stage.CalculatedBackgrounds G (core 0)
  chart : ServedChart (core 0)
  near : Set (ComplexSpace n)
  order : ℕ
  law : JointGrowth.FiniteListLaw chart near order fun i =>
    { core := core i
      backgroundAtlas_frame := atlas i
      background_frame := background i
      logarithm_frame := logarithm i
      realLift_frame := (slots i).lift.trans (slots 0).lift.symm
      freeDomain_frame := free i }
  one : JointGrowth.OneCeilingRooms chart near
  cofinal : Stage.RoomCofinal S.context (core 0)

namespace SolvedList

variable {G : LiftedImplicitGraph S R branch} {s : ℕ} [NeZero s]
  {old : Fin s → RealPacketField Tag F (n + q) (Fin.append b u)} (Z : SolvedList G old)

/-- The members of the solved list over the frame of its first member. -/
def atoms : Fin s → FrameAtom (Z.core 0) := fun i =>
  { core := Z.core i
    backgroundAtlas_frame := Z.atlas i
    background_frame := Z.background i
    logarithm_frame := Z.logarithm i
    realLift_frame := (Z.slots i).lift.trans (Z.slots 0).lift.symm
    freeDomain_frame := Z.free i }

/-- One coherence order serves every member of the solved list. -/
theorem coherent : JointGrowth.ListCoherent Z.core Z.order := fun e => Z.law.coherent e

/-- The requests of the solved list are answered over its chart. -/
theorem served : JointGrowth.AnsweredLaw Z.chart Z.atoms := Z.law.answered

theorem sharedFrame : Stage.SharedFrame Z.core := fun i => ⟨Z.atlas i, Z.logarithm i, Z.domain i⟩

theorem wide : WideFrame (Z.core 0) := ⟨Z.chart.toWideChart⟩

/-- The solved list has a joint law. -/
theorem listed (joint : JointGrowth.JointLawOfServed) : JointGrowth.Listed (Z.core 0) Z.core := by
  have inside (i : Fin s) : (Z.core 0).realDomain ⊆ (Z.core i).realDomain := (Z.domain i).symm.subset
  exact JointGrowth.Listed.of_joint _ inside (joint (Z.core 0) Z.chart _ Z.regime inside Z.coherent.coherent Z.served)

/-- The solved list is recorded: its finite list law over its chart gives the law of the list and of its recuts. -/
theorem recorded (joint : JointGrowth.JointLawOfServed) : JointGrowth.Recorded (Z.core 0) Z.core := by
  have inside (i : Fin s) : (Z.core 0).realDomain ⊆ (Z.core i).realDomain := (Z.domain i).symm.subset
  have law : JointGrowth.ListedLaw (Z.core 0) Z.atoms := ⟨Z.chart, Z.near, Z.order, Z.law, Z.one, Z.regime, 0, rfl⟩
  exact JointGrowth.Recorded.of_law Z.atoms inside law law.recuts
    (joint (Z.core 0) Z.chart _ Z.regime inside Z.coherent.coherent Z.served)

end SolvedList

/-- Every solved list is recorded: listed with the law of a list, of its recuts and a joint law of its members.
Source: `04-calculus.tex:34–77,210–241,407–432`. -/
def SolvedListsRecorded : Prop :=
  ∀ {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
    {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {R : PacketRealImplicitRoom S}
    {branch : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R branch} {s : ℕ} [NeZero s]
    {old : Fin s → RealPacketField Tag F (n + q) (Fin.append b u)} (Z : SolvedList G old),
    JointGrowth.Recorded (Z.core 0) Z.core

/-- The joint law of served lists records every solved list. -/
theorem SolvedListsRecorded.of_joint (joint : JointGrowth.JointLawOfServed) : SolvedListsRecorded :=
  fun Z => Z.recorded joint

/-- An old list contains the equations of a square, on its own real room. The defects of the solved coordinates
have the sources of the equations, so the equations are estimated together with the list.
Source: `04-calculus.tex:223–241,663–673,943–1016`. -/
def CarriesEquations (P : OrdinaryImplicitProblem Tag F n q b u) {s : ℕ}
    (old : Fin s → RealPacketField Tag F (n + q) (Fin.append b u)) : Prop :=
  ∀ c, ∃ (e : Fin s) (inside : Inside (P.equation c) (old e).core.ordinaryDomain (old e).core.freeDomain),
    (old e).core = recut (P.equation c) _ _ inside

/-- An old list contains the context of a square, on its own real room. The re-expanded coefficients read the owning
derivative symbols of the context, so they are estimated together with the list.
Source: `04-calculus.tex:223–241,663–673,943–1016`. -/
def CarriesContext (S : RealSquarePacketSystem P) {s : ℕ}
    (old : Fin s → RealPacketField Tag F (n + q) (Fin.append b u)) : Prop :=
  ∃ (e : Fin s) (inside : Inside S.context (old e).core.ordinaryDomain (old e).core.freeDomain),
    (old e).core = recut S.context _ _ inside

/-- The law of a finite list over a served chart of the frame passes to its solved list on one comparison graph.
The served chart comes first, with one neighbourhood, one coherence order and one ceiling of the angles for every
request; then a list over it with the law of a finite list which contains the equations of the square; then the graph;
then every list whose first member restricts the frame and which has the law of a finite list over the same chart
restricted to that member, with the same neighbourhood and order. Its solved list has the law of a finite list over a
served chart of its frame below one ceiling of the angles.
Source: `04-calculus.tex:210–241,663–673,795–1105`. -/
def SolvesServedLists (S : RealSquarePacketSystem P) : Prop :=
  ∀ (V : ServedChart S.context) (near : Set (ComplexSpace (n + q))) (order : ℕ), JointGrowth.OneCeilingRooms V near →
    ∀ (s₀ : ℕ) [NeZero s₀] (equations : Fin s₀ → RealPacketField Tag F (n + q) (Fin.append b u)),
      PacketRestriction S.context (equations 0).core → CarriesEquations P equations → CarriesContext S equations →
      (∀ e, (equations e).core.tree.array.IsPositive → AngularRoomLaw V (equations e).core) →
      JointGrowth.ListedOn V near order (fun i => (equations i).core) →
      ∃ (R : PacketRealImplicitRoom S) (branch : RealOrdinaryBranch R.problem) (G : LiftedImplicitGraph S R branch),
        ComparisonGraph G ∧ ∀ (s : ℕ) [NeZero s] (old : Fin s → RealPacketField Tag F (n + q) (Fin.append b u)),
          ∀ restrict : PacketRestriction S.context (old 0).core, CarriesEquations P old → CarriesContext S old →
          (∀ e, (old e).core.tree.array.IsPositive → AngularRoomLaw (V.restrict restrict) (old e).core) →
          JointGrowth.ListedOn (V.restrict restrict) near order (fun i => (old i).core) → Nonempty (SolvedList G old)

end Solved

namespace StageHistory

variable {Tag₀ Tag : Type} {m₀ k₀ n₀ m n k q d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {u : Space q}
  {P : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core}

/-- The frame has a served chart with one neighbourhood and one coherence order for every request, whose rooms are
served below one ceiling of the angles. The stored scalars have the law of a finite list over it; every evaluated list
of old raw expressions has the law of a finite list over it restricted to the context of the list, which is a
restriction of the frame, with the same neighbourhood and order: an analytic step may leave a smaller room.
Source: `04-calculus.tex:34–77,210–241,1068–1087`. -/
def ServedLists (H : StageHistory source Y B) : Prop :=
  ∃ (V : ServedChart (Y 0).core) (near : Set (ComplexSpace (n + q))) (order : ℕ), JointGrowth.OneCeilingRooms V near ∧
    (JointGrowth.ListedOn V near order (fun i => (Y i).core) ∧
      ∀ e, (Y e).core.tree.array.IsPositive → AngularRoomLaw V (Y e).core) ∧
    ∀ (size : ℕ) (fs : Fin size → PacketFormula (d + 1) (n + q) m k)
      (ok : (Stage.evaluateList Y B fs).isSome),
      JointGrowth.ListedOn (V.restrict (Stage.evaluatedList_context ((Stage.evaluateList Y B fs).get ok))) near order
          (fun i => (H.oldList fs ok i).core) ∧
        ∀ e, (H.oldList fs ok e).core.tree.array.IsPositive →
          AngularRoomLaw (V.restrict (Stage.evaluatedList_context ((Stage.evaluateList Y B fs).get ok)))
            (H.oldList fs ok e).core

/-- The parts give the solution of a regular square with all old raw expressions, when every solved list is recorded.
Source: `04-calculus.tex:210–241,663–673,943–1105`. -/
theorem rawSolve_of_listed (H : StageHistory source Y B) (recorded : SolvedListsRecorded)
    (served : H.ServedLists) (indices : Fin q → Fin (d + 1)) (reg : Stage.Regular Y indices)
    (solves : SolvesServedLists (Stage.system Y indices H.ready reg)) : H.RawSolve indices reg := by
  obtain ⟨V, near, order, one, served₀, servedOld⟩ := served
  have equations₀ : CarriesEquations (Stage.problem Y indices H.ready reg) Y :=
    fun c => ⟨indices c, ⟨(Y (indices c)).core.ordinaryDomain_open, (Y (indices c)).core.ordinary_contains,
      (Y (indices c)).core.freeDomain_open, fun x hx => ((Y (indices c)).core.real_domain_product x).mpr hx⟩,
      (recut_self _ _).symm⟩
  have context₀ : CarriesContext (Stage.system Y indices H.ready reg) Y :=
    ⟨0, ⟨(Y 0).core.ordinaryDomain_open, (Y 0).core.ordinary_contains, (Y 0).core.freeDomain_open,
      fun x hx => ((Y 0).core.real_domain_product x).mpr hx⟩, (recut_self _ _).symm⟩
  obtain ⟨R, branch, G, comparison, solve⟩ :=
    solves V near order one (d + 1) Y (H.compatible 0) equations₀ context₀ served₀.2 served₀.1
  refine ⟨R, branch, G, comparison, fun size fs ok => ?_, ?_⟩
  · have : NeZero (d + 1 + size) := ⟨by omega⟩
    have equations : CarriesEquations (Stage.problem Y indices H.ready reg) (H.oldList fs ok) :=
      fun c => ⟨Fin.castAdd size (indices c), H.oldList_stored fs ok (indices c)⟩
    have context : CarriesContext (Stage.system Y indices H.ready reg) (H.oldList fs ok) :=
      ⟨Fin.castAdd size 0, H.oldList_stored fs ok 0⟩
    obtain ⟨Z⟩ := solve (d + 1 + size) (H.oldList fs ok) (Stage.evaluatedList_context _) equations context
      (servedOld size fs ok).2 (servedOld size fs ok).1
    exact ⟨Z.core, recorded Z, Z.sharedFrame, Z.slots, Z.wide⟩
  · obtain ⟨Z⟩ := solve (d + 1) Y (H.compatible 0) equations₀ context₀ served₀.2 served₀.1
    exact ⟨Z.core, recorded Z, Z.sharedFrame, Z.slots, Z.arrays, Z.backgrounds, Z.wide, Z.cofinal⟩

/-- The parts give the solution of a regular square with all old raw expressions.
Source: `04-calculus.tex:210–241,663–673,943–1105`. -/
theorem rawSolve_of_parts (H : StageHistory source Y B) (joint : JointGrowth.JointLawOfServed)
    (served : H.ServedLists) (indices : Fin q → Fin (d + 1)) (reg : Stage.Regular Y indices)
    (solves : SolvesServedLists (Stage.system Y indices H.ready reg)) : H.RawSolve indices reg :=
  H.rawSolve_of_listed (SolvedListsRecorded.of_joint joint) served indices reg solves

#print axioms JointGrowth.ListedLaw.recuts
#print axioms SolvedList.recorded
#print axioms SolvedListsRecorded.of_joint
#print axioms rawSolve_of_listed
#print axioms rawSolve_of_parts

end StageHistory

end Hilbert16.CleanRoom
