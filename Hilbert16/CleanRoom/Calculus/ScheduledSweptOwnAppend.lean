import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.InitialChartTraceList
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.ScheduledSweptList
import Hilbert16.CleanRoom.Calculus.ScheduledSweptOwnExtension
import Hilbert16.CleanRoom.Calculus.ScheduledSweptOwnInitial
import Hilbert16.CleanRoom.Calculus.ScheduledSweptOwnLater
import Hilbert16.CleanRoom.Calculus.ScheduledUnreservedClasses
import Hilbert16.CleanRoom.Calculus.TraceChartCopies
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.WeightedCurves.SweptListAnswers
import Hilbert16.CleanRoom.WeightedCurves.SweptListExtension
import Hilbert16.CleanRoom.WeightedCurves.SweptOwnPlans
import Hilbert16.TerminalAtlas.InitialChartCore
/-! # Append measured primitive calls on the common chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.TerminalAtlas
open Hilbert16.TerminalAtlas.InitialChartData

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)} {order : ℕ}
  {Y : Fin v → FrameAtom C}

/-- The new member's actual plans and sweeps append to the selected
answers without changing the served chart, ordinary room or order. -/
theorem MeasuredSweptList.appendSwept (law : MeasuredSweptList V near order Y) (Z : FrameAtom C)
    (marks : TerminalMarksFree Z.core.toPacketAtlas)
    (reads : ReadsAtMarks V.carrier V.mark C → ReadsAtMarks V.carrier V.mark Z.core)
    (coherent : ∀ (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest Z.core R),
      PacketCoherence Z.core order plan)
    (answers : ∃ g : PacketRequest m n k b → ℝ,
      (∀ P Q, P.SameGrowthShape Q → g P = g Q) ∧ ∃ own : SweptOwnPlans V Z g, own.MeasuredItems)
    (inside : Z.core.realDomain ⊆ C.realDomain) (pruned : ZeroPrefixPruned Z.core) :
    MeasuredSweptList V near order (Fin.snoc (α := fun _ => FrameAtom C) Y Z) := by
  have finite := law.finite
  obtain ⟨c₀, context⟩ := law.frame
  obtain ⟨G, shape, S, short, initial, later⟩ := law.selected
  obtain ⟨g, shaped, own, measured⟩ := answers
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
  refine ⟨?_, law.one, law.windows, law.backgroundJets, law.common, law.regime, ⟨Fin.castSucc c₀, retained⟩,
    _, shapeNext, next, shortNext,
    own.measuredInitial_extendSwept S short c₀ finSuccEquivLast finSuccEquivLast.injective measured initial,
    own.measuredLater_extendSwept S short c₀ finSuccEquivLast finSuccEquivLast.injective measured later⟩
  refine ⟨finite.service, finite.background_marks, fun e => ?_, ⟨finite.reads.1, fun e => ?_⟩,
    fun e => ?_, ⟨_, shapeNext, ⟨next⟩⟩, fun e => ?_, fun e => ?_⟩
  · rcases finSuccEquivLast e with _ | x
    · exact marks
    · exact finite.marks x
  · rcases finSuccEquivLast e with _ | x
    · exact reads finite.reads.1
    · exact finite.reads.2 x
  · rcases finSuccEquivLast e with _ | x
    · exact coherent
    · exact finite.coherent x
  · rcases finSuccEquivLast e with _ | x
    · exact inside
    · exact finite.inside x
  · rcases finSuccEquivLast e with _ | x
    · exact pruned
    · exact finite.zero_pruned x

variable {a : ℕ} {kernel : ScalarKernel a} {model : PrimitiveCertificate kernel}
  {D : RealFlagCoordinates F n b}
  {G : PrimitiveFlagMap model D} {word : List (Fin a)} {E : FlagChartExtension D} {X : Set (Space k)}
  (hm : 0 < m) (opened : IsOpen X) (free : X ⊆ D.freeDomain)

local notation "L" => initialChartCore D hm E X opened free

/-- An actual chart member whose plans supply swept replies appends to
that same list, with its marks, room and raw packet unchanged. -/
theorem measuredSweptList_initialChart_append {T : Fin v → FrameAtom L} {chart : ServedChart L}
    (law : MeasuredSweptList chart near order T)
    (U : ChartFramePacket G word E X)
    (plans : ∃ g : PacketRequest m n k b → ℝ,
      (∀ P Q, P.SameGrowthShape Q → g P = g Q) ∧
      ∃ own : SweptOwnPlans chart (initialChartAtom hm opened free U) g, own.MeasuredItems)
    (copies : ∀ sign α, let g := U.core.raw sign α
      ∀ (t : FlagLift F) (r : g.Representative), ∃ s : g.Representative,
        g.tag s = t ∧ g.domain s = g.domain r ∧ g.value s = g.value r)
    (injective : Function.Injective U.core.primitiveLift) (pruned : ZeroPrefixPruned U.core) :
    MeasuredSweptList chart near order (Fin.snoc (α := fun _ => FrameAtom L) T (initialChartAtom hm opened free U)) := by
  let Z := initialChartAtom hm opened free U
  refine law.appendSwept Z (fun sign ν r t => copies sign (PacketLabel.leaf m ν) t r) ?_
    (coherence_of_injective_lift Z.core injective (order := order)) plans
    (initialChartAtom_realDomain hm opened free U).le pruned
  intro read
  refine ReadsAtMarks.of_rawCopies (V := chart) read Z fun sign α _ t' y r => ?_
  obtain ⟨s, tag, domain, value⟩ := copies sign α t' r.representative
  exact ⟨⟨s, domain.symm ▸ r.contains, tag⟩, EventuallyEq.of_eq value.symm⟩

#print axioms MeasuredSweptList.appendSwept
#print axioms measuredSweptList_initialChart_append

end Hilbert16.CleanRoom.JointGrowth
