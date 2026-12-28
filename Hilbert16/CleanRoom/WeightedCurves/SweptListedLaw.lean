import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawOwnMember
import Hilbert16.CleanRoom.WeightedCurves.SweptListAnswers
import Hilbert16.CleanRoom.WeightedCurves.SweptListExtension
import Hilbert16.CleanRoom.WeightedCurves.SweptOwnPlans
import Hilbert16.RequestRooms.AngularRooms
/-! # A recorded list on its native safe windows

The answers of one served chart can retain the shorter windows of the
sweeps of its members. They still pay the full-window law of the list.
Source: `03-separation.tex:91–112,149–205`; `04-calculus.tex:95–127,223–241`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)} {order : ℕ}
  {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}

/-- The selected answers of the finite list have their native short
windows on the same chart as its finite list law. -/
def SweptListedLaw (C : PacketCore Tag F n b) (Y : Fin v → FrameAtom C) : Prop :=
  ∃ (V : ServedChart C) (near : Set (ComplexSpace n)) (order : ℕ),
    FiniteListLaw V near order Y ∧ OneCeilingRooms V near ∧ Nonempty (PacketRegimeWitness C) ∧
    (∃ c₀ : Fin v, (Y c₀).core = C) ∧
    ∃ G : Fin v → PacketRequest m n k b → ℝ,
      (∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) ∧
      ∃ answers : ListAnswers V Y G, answers.ShortWindows

/-- Selected short-window answers give the list law at the original
width of the request. -/
theorem SweptListedLaw.listed (law : SweptListedLaw C Y) : ListedLaw C Y := by
  obtain ⟨V, near, order, finite, one, regime, context, _⟩ := law
  exact ⟨V, near, order, finite, one, regime, context⟩

/-- A list with empty sweeps starts the construction of the selected
answers at the native short width. -/
theorem SweptListedLaw.of_empty (law : FiniteListLaw V near order Y) (one : OneCeilingRooms V near)
    (regime : PacketRegimeWitness C) (c₀ : Fin v) (context : (Y c₀).core = C)
    (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) (S : ListAnswers V Y G)
    (empty : ∀ a, S.good a = GoodSweeps.empty V.chart) : SweptListedLaw C Y :=
  ⟨V, near, order, law, one, ⟨regime⟩, ⟨c₀, context⟩, G, shape, S, S.shortWindows_of_empty empty⟩

/-- The new member's actual plans and sweeps append to the selected
answers without changing the served chart, ordinary room or order. -/
theorem SweptListedLaw.appendSwept (law : SweptListedLaw C Y) (Z : FrameAtom C)
    (marks : TerminalMarksFree Z.core.toPacketAtlas)
    (reads : ∀ W : ServedChart C, ReadsAtMarks W.carrier W.mark C → ReadsAtMarks W.carrier W.mark Z.core)
    (coherent : ∀ (order : ℕ) (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest Z.core R),
      PacketCoherence Z.core order plan)
    (answers : ∀ W : ServedChart C, ∃ g : PacketRequest m n k b → ℝ,
      (∀ P Q, P.SameGrowthShape Q → g P = g Q) ∧ Nonempty (SweptOwnPlans W Z g))
    (inside : Z.core.realDomain ⊆ C.realDomain) (pruned : ZeroPrefixPruned Z.core) :
    SweptListedLaw C (Fin.snoc (α := fun _ => FrameAtom C) Y Z) := by
  obtain ⟨V, near, order, finite, one, regime, ⟨c₀, context⟩, G, shape, S, short⟩ := law
  obtain ⟨g, shaped, ⟨own⟩⟩ := answers V
  have same : (Fin.snoc (α := fun _ => FrameAtom C) Y Z) = fun e => extendedList Y Z (finSuccEquivLast e) := by
    funext e
    refine Fin.lastCases ?_ (fun x => ?_) e
    · rw [Fin.snoc_last, finSuccEquivLast_last]
      rfl
    · rw [Fin.snoc_castSucc, finSuccEquivLast_castSucc]
      rfl
  let next := own.extendSwept S short c₀ finSuccEquivLast finSuccEquivLast.injective
  have shortNext := own.extendSwept_shortWindows S short c₀ finSuccEquivLast finSuccEquivLast.injective
  have shapeNext : ∀ e P Q, P.SameGrowthShape Q →
      extendedGrowth G g (finSuccEquivLast e) P = extendedGrowth G g (finSuccEquivLast e) Q := by
    intro e P Q alike
    rcases finSuccEquivLast e with _ | x
    · exact shaped P Q alike
    · exact shape x P Q alike
  have retained : (Fin.snoc (α := fun _ => FrameAtom C) Y Z (Fin.castSucc c₀)).core = C := by
    rw [Fin.snoc_castSucc]
    exact context
  rw [same] at retained ⊢
  refine ⟨V, near, order, ?_, one, regime, ⟨Fin.castSucc c₀, retained⟩, _, shapeNext, next, shortNext⟩
  refine ⟨finite.service, finite.background_marks, fun e => ?_, ⟨finite.reads.1, fun e => ?_⟩,
    fun e => ?_, ⟨_, shapeNext, ⟨next⟩⟩, fun e => ?_, fun e => ?_⟩
  · rcases finSuccEquivLast e with _ | x
    · exact marks
    · exact finite.marks x
  · rcases finSuccEquivLast e with _ | x
    · exact reads V finite.reads.1
    · exact finite.reads.2 x
  · rcases finSuccEquivLast e with _ | x
    · exact coherent order
    · exact finite.coherent x
  · rcases finSuccEquivLast e with _ | x
    · exact inside
    · exact finite.inside x
  · rcases finSuccEquivLast e with _ | x
    · exact pruned
    · exact finite.zero_pruned x

/-- An own reply already safe at every ready column may share the
short windows of a list without adding a sweep. -/
def OwnPlans.withoutSweeps {Z : FrameAtom C} {g : PacketRequest m n k b → ℝ} (own : OwnPlans V Z g) :
    SweptOwnPlans V Z g where
  toOwnPlanRequests := own.toOwnPlanRequests
  good _ := GoodSweeps.empty V.chart
  good_fits _ := subset_univ _
  good_orders _ := ⟨Nat.zero_le _, Nat.zero_le _⟩
  reply R O J closed planned later fits box _ _ A angular carried rates seed lifts _ _ := by
    obtain ⟨E, D, lift, cutoff, cuts, back, grows, names, sources, cross, columns⟩ :=
      own.reply O J closed ⟨R, planned⟩ later fits box A angular carried rates seed lifts
    exact ⟨E, D, lift, cutoff, cuts, back, grows, names, sources, cross, fun i u start ready _ => columns i u start ready⟩

#print axioms SweptListedLaw.appendSwept
#print axioms OwnPlans.withoutSweeps

end Hilbert16.CleanRoom.JointGrowth
