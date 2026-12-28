import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.CalculatedArrays
import Hilbert16.CleanRoom.Calculus.AngularChartLaw
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.SolvedList
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.OldList
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RawInvariant
import Hilbert16.CleanRoom.RawPullback
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.RawSubsystem
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.OrphanAngular
import Hilbert16.CleanRoom.Tools.StackGraphCases
/-! # The extra solve from served lists

A finite list of a raw stack which indexes no positive history is served as the list of a
history is: one served chart of its frame with one neighbourhood and one coherence order for
every request, whose rooms are served below one ceiling of the angles; the list and every
evaluated list of old raw expressions have the law of a finite list over it, and every positive
member has the angular law with one room over the chart.

Then the regular positive subsystem of the list is solved by the solver of served lists, as
a history is: the context and the equations are members of the list and of each evaluated
list, the joint law of served lists gives the joint law of each pulled-back list, and the
stored slots alone are carried with the calculated coefficients of the positive ones. The
served lists also give the angular rooms of the positive slots.
Source: `04-calculus.tex:197–241,494–605,663–673,943–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StackCases

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination

section Lists

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}

variable {q : ℕ} {u : Space q}

/-- The served lists of a list with its anchors, as `StageHistory.ServedLists` states them for
the list of a history: one served chart of the frame with one neighbourhood and one coherence
order for every request, whose rooms are served below one ceiling of the angles; the list has the
law of a finite list over it, and every evaluated list of old raw expressions over it restricted to
the context of the evaluated list, with the same neighbourhood and order.
Source: `04-calculus.tex:34–77,210–241,1068–1087`. -/
def ServedListsOf (Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u))
    (B : PacketRegimeWitness (Y 0).core) : Prop :=
  ∃ (V : ServedChart (Y 0).core) (near : Set (ComplexSpace (n + q))) (order : ℕ),
    JointGrowth.OneCeilingRooms V near ∧
    (JointGrowth.ListedOn V near order (fun i => (Y i).core) ∧
      ∀ e, (Y e).core.tree.array.IsPositive → AngularRoomLaw V (Y e).core) ∧
    ∀ (size : ℕ) (fs : Fin size → PacketFormula (d + 1) (n + q) m k)
      (ok : (Stage.evaluateList Y B fs).isSome),
      JointGrowth.ListedOn (V.restrict (Stage.evaluatedList_context ((Stage.evaluateList Y B fs).get ok))) near order
          (fun i => (Stage.oldList Y B fs ok i).core) ∧
        ∀ e, (Stage.oldList Y B fs ok e).core.tree.array.IsPositive →
          AngularRoomLaw (V.restrict (Stage.evaluatedList_context ((Stage.evaluateList Y B fs).get ok)))
            (Stage.oldList Y B fs ok e).core

/-- The served lists of a list give the angular rooms of its positive slots. -/
theorem ServedListsOf.rooms {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
    {B : PacketRegimeWitness (Y 0).core} (h : ServedListsOf Y B) : AngularRoomSlots Y := by
  obtain ⟨V, _, _, _, ⟨_, rooms⟩, _⟩ := h
  exact ⟨V, rooms⟩

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- On the list of a history these are its served lists. -/
theorem servedLists_iff {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
    {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B) :
    H.ServedLists ↔ ServedListsOf Y B := Iff.rfl

end Lists

section Parts

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}

set_option backward.isDefEq.respectTransparency false in
/-- The served lists of a list with a positive context give the solution of a regular positive
subsystem with all old raw expressions, when every solved list is recorded, from the solver of served lists for the
square of the subsystem.
Source: `04-calculus.tex:210–241,663–673,943–1105`. -/
theorem rawStep_of_listed (recorded : SolvedListsRecorded)
    {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
    {B : PacketRegimeWitness (Y 0).core} (raw : Stage.RawReady Y) (served : ServedListsOf Y B)
    (idx : Fin q → Fin (d + 1)) (ready : Stage.SolverReady (Stage.subsystem Y idx))
    (reg : Stage.Regular (Stage.subsystem Y idx) Fin.succ)
    (solves : SolvesServedLists (Stage.system (Stage.subsystem Y idx) Fin.succ ready reg)) :
    Stage.RawStep Y B idx ready reg := by
  obtain ⟨V, near, order, one, served₀, servedOld⟩ := served
  have equations₀ : CarriesEquations (Stage.problem (Stage.subsystem Y idx) Fin.succ ready reg) Y :=
    fun c => ⟨idx c, ⟨(Y (idx c)).core.ordinaryDomain_open, (Y (idx c)).core.ordinary_contains,
      (Y (idx c)).core.freeDomain_open, fun x hx => ((Y (idx c)).core.real_domain_product x).mpr hx⟩,
      (recut_self _ _).symm⟩
  have context₀ : CarriesContext (Stage.system (Stage.subsystem Y idx) Fin.succ ready reg) Y :=
    ⟨0, ⟨(Y 0).core.ordinaryDomain_open, (Y 0).core.ordinary_contains, (Y 0).core.freeDomain_open,
      fun x hx => ((Y 0).core.real_domain_product x).mpr hx⟩, (recut_self _ _).symm⟩
  obtain ⟨R, branch, G, comparison, solve⟩ :=
    solves V near order one (d + 1) Y (raw.2.2.1 0) equations₀ context₀ served₀.2 served₀.1
  refine ⟨R, branch, G, comparison, fun size fs ok => ?_, ?_⟩
  · have : NeZero (d + 1 + size) := ⟨by omega⟩
    have equations : CarriesEquations (Stage.problem (Stage.subsystem Y idx) Fin.succ ready reg)
        (Stage.oldList Y B fs ok) :=
      fun c => ⟨Fin.castAdd size (idx c), Stage.evaluatedList_stored_core _ (idx c)⟩
    have context : CarriesContext (Stage.system (Stage.subsystem Y idx) Fin.succ ready reg)
        (Stage.oldList Y B fs ok) :=
      ⟨Fin.castAdd size 0, Stage.evaluatedList_stored_core _ 0⟩
    obtain ⟨Z⟩ := solve (d + 1 + size) (Stage.oldList Y B fs ok)
      (Stage.evaluatedList_context ((Stage.evaluateList Y B fs).get ok))
      equations context (servedOld size fs ok).2 (servedOld size fs ok).1
    exact ⟨Z.core, recorded Z, Z.sharedFrame, Z.slots, Z.wide⟩
  · obtain ⟨Z⟩ := solve (d + 1) Y (raw.2.2.1 0) equations₀ context₀ served₀.2 served₀.1
    exact ⟨Z.core, recorded Z, Z.sharedFrame, Z.slots, Z.arrays, Z.backgrounds, Z.wide, Z.cofinal⟩

/-- The served lists of a list with a positive context give the solution of a regular positive
subsystem with all old raw expressions, from the joint law of served lists and the solver of
served lists for the square of the subsystem.
Source: `04-calculus.tex:210–241,663–673,943–1105`. -/
theorem rawStep_of_parts (joint : JointGrowth.JointLawOfServed)
    {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
    {B : PacketRegimeWitness (Y 0).core} (raw : Stage.RawReady Y) (served : ServedListsOf Y B)
    (idx : Fin q → Fin (d + 1)) (ready : Stage.SolverReady (Stage.subsystem Y idx))
    (reg : Stage.Regular (Stage.subsystem Y idx) Fin.succ)
    (solves : SolvesServedLists (Stage.system (Stage.subsystem Y idx) Fin.succ ready reg)) :
    Stage.RawStep Y B idx ready reg :=
  rawStep_of_listed (SolvedListsRecorded.of_joint joint) raw served idx ready reg solves

#print axioms rawStep_of_listed
#print axioms rawStep_of_parts

end Parts

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} (source : RootCertificate P A)

/-- The list of a raw stack which indexes no positive history is served as the list of a
history is. Source: `04-calculus.tex:34–77,210–241,663–673,1068–1105`. -/
def RawServedLists : Prop :=
  ∀ {Tag : Type} {M N K d q : ℕ} {G : FlagSignature M K} {c : Space N} {u : Space q}
    {Y : Fin (d + 1) → RealPacketField Tag G (N + q) (Fin.append c u)}
    {B : PacketRegimeWitness (Y 0).core}, RawStack source Y B →
    ¬ Nonempty (StageHistory source Y B) → ServedListsOf Y B

/-- The solver of served lists for every regular square.
Source: `04-calculus.tex:210–241,663–673,795–1105`. -/
def SolvesEverySquare : Prop :=
  ∀ {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
    {P : OrdinaryImplicitProblem Tag F n q b u} (S : RealSquarePacketSystem P), SolvesServedLists S

variable {source}

/-- The extra solve, when every solved list is recorded, from the solver of served lists and the served lists of the
raw stacks which index no positive history.
Source: `04-calculus.tex:210–241,943–953,1068–1105`. -/
theorem extraSolve_of_listed (recorded : SolvedListsRecorded) (solves : SolvesEverySquare)
    (served : RawServedLists source) : ExtraSolve source := by
  intro Tag M N K d q G c u Y B H none idx pos reg
  exact rawStep_of_listed recorded H.ready (served H none) idx (H.subsystem_ready idx pos) reg (solves _)

/-- The extra solve from the joint law of served lists, the solver of served lists and the
served lists of the raw stacks which index no positive history.
Source: `04-calculus.tex:210–241,943–953,1068–1105`. -/
theorem extraSolve_of_served (joint : JointGrowth.JointLawOfServed) (solves : SolvesEverySquare)
    (served : RawServedLists source) : ExtraSolve source :=
  extraSolve_of_listed (SolvedListsRecorded.of_joint joint) solves served

#print axioms extraSolve_of_listed
#print axioms extraSolve_of_served

end Hilbert16.CleanRoom.StackCases
