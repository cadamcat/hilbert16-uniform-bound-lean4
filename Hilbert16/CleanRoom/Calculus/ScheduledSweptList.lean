import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularOperandPrecisionTransport
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.ScheduledClassBase
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.ScheduledListRuleControls
import Hilbert16.CleanRoom.Calculus.ScheduledListRuleReply
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledRuleSelection
import Hilbert16.CleanRoom.Calculus.ScheduledUnreservedClasses
import Hilbert16.CleanRoom.Calculus.SweptListRule
import Hilbert16.CleanRoom.Calculus.SweptRecipeRules
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowBoundedOrders
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
import Hilbert16.CleanRoom.WeightedCurves.SweptListAnswers
import Hilbert16.CleanRoom.WeightedCurves.SweptListedLaw
/-! # Finite calculations with a common source floor on a primitive chart -/

set_option autoImplicit false

open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial
open LaterWordsDraft

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)} {order : ℕ}
  {Y : Fin v → FrameAtom C} {Z : FrameAtom C}

/-- At depth zero the same chart serves every order. The selected
answers retain a positive source floor on each finite class.
Source: `04-calculus.tex:34–77,90–139,223–241,662–673`. -/
structure MeasuredSweptList (V : ServedChart C) (near : Set (ComplexSpace n)) (order : ℕ)
    (Y : Fin v → FrameAtom C) : Prop where
  finite : FiniteListLaw V near order Y
  one : OneCeilingRooms V near
  windows : ChartWindowService V
  backgroundJets : ∀ J, WindowBackgroundsIn V.chart near J
  common : ∃ depth : RayDepth V.chart, ∀ p : ℝ, 2 < p → p ≤ V.power → ∀ Q : PacketRequest m n k b,
    WindowServesRoomsWith V.chart V.mark V.order p near depth (9 + Q.jetOrder + Q.taylorOrder) Q
  regime : Nonempty (PacketRegimeWitness C)
  frame : ∃ c, (Y c).core = C
  selected : ∃ G : Fin v → PacketRequest m n k b → ℝ,
    (∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) ∧
    ∃ answers : ListAnswers V Y G, answers.ShortWindows ∧ answers.MeasuredInitial ∧ answers.MeasuredLater

theorem MeasuredSweptList.commonFrame (law : MeasuredSweptList V near order Y) :
    CommonFrameRooms V near := by
  obtain ⟨depth, service⟩ := law.common
  refine ⟨law.finite.service.neighbourhood, law.backgroundJets, depth, fun _ => 1,
    fun _ => one_pos, fun B => ⟨9 + B + B, ?_⟩⟩
  intro p low high Q jet taylor _
  exact (service p low high Q).restrict_room_raise_jets subset_rfl (by omega)

#print axioms MeasuredSweptList.commonFrame

namespace MeasuredSweptList

theorem swept (law : MeasuredSweptList V near order Y) : SweptListedLaw C Y := by
  obtain ⟨G, shape, answers, short, _⟩ := law.selected
  exact ⟨V, near, order, law.finite, law.one, law.regime, law.frame, G, shape, answers, short⟩

theorem listed (law : MeasuredSweptList V near order Y) : ListedLaw C Y := law.swept.listed

theorem recorded (law : MeasuredSweptList V near order Y)
    (covers : ∀ e, C.realDomain ⊆ (Y e).core.realDomain) :
    ScheduledPreparedRecorded C (fun e => (Y e).core) := by
  obtain ⟨G, shape, answers, short, initial, later⟩ := law.selected
  exact answers.scheduledRecord_of_measuredClasses law.finite law.commonFrame law.one law.windows law.regime law.frame
    covers shape short initial later

/-- Extend on this chart with the actual inner answers and the new
source floor computed from them. The real and complex rooms of the
list, its marked windows and its coherence order stay fixed.
Source: `04-calculus.tex:223–241,245–354,407–432`. -/
theorem appendRule (law : MeasuredSweptList V near order Y)
    (finite : FiniteListLaw V near order (Fin.snoc Y Z))
    (append : ∀ (G : Fin v → PacketRequest m n k b → ℝ),
      (∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) →
      ∃ g : PacketRequest m n k b → ℝ, (∀ P Q, P.SameGrowthShape Q → g P = g Q) ∧
      ∃ rule : ListRule V Y G Z g, ∀ floor : ℝ, 0 < floor → ∃ next : ℝ, 0 < next ∧
        ∀ (answers : ListAnswers V Y G) (a : LongAnswer answers (v + 1)),
          answers.ShortSourceFloor a.inner floor →
          (rule.extend answers finSuccEquivLast finSuccEquivLast.injective).ShortSourceFloor a next) :
    MeasuredSweptList V near order (Fin.snoc Y Z) := by
  obtain ⟨c, context⟩ := law.frame
  refine ⟨finite, law.one, law.windows, law.backgroundJets, law.common, law.regime, ⟨c.castSucc, by rwa [Fin.snoc_castSucc]⟩, ?_⟩
  obtain ⟨G, shape, answers, short, initial, later⟩ := law.selected
  obtain ⟨g, shapeNew, rule, lower⟩ := append G shape
  have propagate : ∀ floor : ℝ, 0 < floor → ∃ next : ℝ, 0 < next ∧
      ∀ a : LongAnswer answers (v + 1), answers.ShortSourceFloor a.inner floor →
        (rule.extend answers finSuccEquivLast finSuccEquivLast.injective).ShortSourceFloor a next := by
    intro floor positive
    obtain ⟨next, next0, propagated⟩ := lower floor positive
    exact ⟨next, next0, propagated answers⟩
  have same : Fin.snoc Y Z = fun e => extendedList Y Z (finSuccEquivLast e) := by
    funext e
    induction e using Fin.lastCases with
    | last => rw [Fin.snoc_last, finSuccEquivLast_last]; rfl
    | cast i => rw [Fin.snoc_castSucc, finSuccEquivLast_castSucc]; rfl
  rw [same]
  refine ⟨fun e => extendedGrowth G g (finSuccEquivLast e), ?_,
    rule.extend answers finSuccEquivLast finSuccEquivLast.injective,
    rule.extend_shortWindows answers short finSuccEquivLast finSuccEquivLast.injective,
    rule.measuredInitial_extend answers finSuccEquivLast finSuccEquivLast.injective propagate initial,
    rule.measuredLater_extend answers finSuccEquivLast finSuccEquivLast.injective propagate later⟩
  intro e P Q agrees
  change extendedGrowth G g (finSuccEquivLast e) P = extendedGrowth G g (finSuccEquivLast e) Q
  cases finSuccEquivLast e with
  | none => exact shapeNew P Q agrees
  | some i => exact shape i P Q agrees

/-- Extend a measured list by a scalar with one operand and a fixed
positive share of the operand's source precision. -/
theorem appendOperand (law : MeasuredSweptList V near order Y)
    (finite : FiniteListLaw V near order (Fin.snoc Y Z)) {x : Fin v}
    (map : OperandMap (Y x) Z) {factor : ℝ} (positive : 0 < factor)
    (estimates : map.EstimatesWithPrecision (fun _ _ source join source' join' =>
      factor * source ≤ source' ∧ join' = join)) :
    MeasuredSweptList V near order (Fin.snoc Y Z) := by
  refine law.appendRule finite fun G shape => ⟨_, map.growth_sameShape (shape x), map.rule G (shape x),
    fun floor h => ⟨_, lt_min h (mul_pos positive h), ?_⟩⟩
  intro answers a old
  exact map.shortSourceFloor_extend answers (shape x) factor positive.le (@estimates)
    finSuccEquivLast finSuccEquivLast.injective a old

#print axioms recorded
#print axioms appendRule
#print axioms appendOperand

end MeasuredSweptList

end Hilbert16.CleanRoom.JointGrowth
