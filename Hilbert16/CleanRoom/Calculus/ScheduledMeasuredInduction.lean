import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularNativeMarkedData
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ChartCarriedPlans
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveGrowthFixed
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedNegativePrefixValues
import Hilbert16.CleanRoom.Calculus.PreparedRetainedReplyInputs
import Hilbert16.CleanRoom.Calculus.PreparedSelectedList
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledFixedMarkedRead
import Hilbert16.CleanRoom.Calculus.ScheduledJoinlessSelection
import Hilbert16.CleanRoom.Calculus.ScheduledJointNative
import Hilbert16.CleanRoom.Calculus.ScheduledLocalSources
import Hilbert16.CleanRoom.Calculus.ScheduledMarkedRead
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedAnnouncements
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRoot
import Hilbert16.CleanRoom.Calculus.ScheduledReadySelection
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledSweptCleanup
import Hilbert16.CleanRoom.Calculus.ScheduledSweptList
import Hilbert16.CleanRoom.Calculus.ScheduledSweptMember
import Hilbert16.CleanRoom.Calculus.ScheduledUniformFloors
import Hilbert16.CleanRoom.Calculus.ScheduledUnreservedClasses
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.WeightedCurves.SweptListAnswers
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
import Hilbert16.TerminalAtlas.InitialChartCore
/-! # The initial chart induction at a measured positive scalar -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.Route LaterWordsDraft

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)} {order : ℕ}

/-- The selected scalar uses the same first answers for its datum and
its list. Its marked read includes the native histories on every
retained word, even if a negative child must be removed.
Source: `04-calculus.tex:95–127,223–241,494–537,662–673,1107–1144`. -/
theorem MeasuredSweptList.sourcedScalarInduction
    (law : MeasuredSweptList V near order (fun _ : Fin 1 => FrameAtom.context C))
    (positive : C.tree.array.IsPositive) :
    Nonempty (ScheduledSourcedChart V (fun _ => near) order (fun _ : Fin 1 => FrameAtom.context C)) := by
  obtain ⟨G, shape, answers, short, initial, later⟩ := law.selected
  obtain ⟨regime⟩ := law.regime
  obtain ⟨depth, windows⟩ := law.common
  obtain ⟨D, S, frame, level, growth, marked, pays, chosen, classes, half, rate, joinless, width, _, _, calibrated, _⟩ :=
    law.finite.markedRead_of_commonRoom answers shape short law.finite.service law.one regime
      (fun _ Q _ _ _ => ⟨depth, _, windows V.power V.room le_rfl Q⟩) (law.backgroundJets V.order) 0 positive
  let selected := SelectedPreparedList.ofUnreserved law.finite law.windows shape answers short
  have controls := answers.announces_of_measuredClasses law.finite law.windows shape short initial later
  have sources := (ReserveDraft.ListAnswers.withPreparedReply answers).localSources shape regime order
    (law.finite.coherent 0) law.finite.service (fun _ Q _ _ _ => ⟨depth, _, windows V.power V.room le_rfl Q⟩) (law.backgroundJets V.order)
  refine ⟨⟨⟨selected.scheduledLaw controls, fun _ => subset_rfl, ⟨0, rfl⟩,
    D, frame.carrier, level, frame.receipts, frame.continued, rate, classes,
    ⟨S, marked.2.2.2.2.2.2.1, half⟩, G, shape, selected.scheduledAnswers,
    ⟨short.fits, short.orders, selected.short.reply⟩, controls, fun _ => D, fun _ => level,
    ?_, ?_, fun _ => S, fun _ => marked.2.2.2.2.2.2.1, fun _ => marked.2.2.2.2.1,
    fun _ _ => Or.inr (Or.inl marked)⟩, ?_, ?_, answers.uniformFloors initial later, fun _ => width,
    fun _ => calibrated, fun _ => frame.carrier, fun _ => frame.receipts,
    fun _ _ => marked.2.2.2.2.2.1⟩⟩
  · intro e
    rw [Subsingleton.elim e 0]
    exact growth
  · intro R
    obtain ⟨a, on, same⟩ := chosen R
    let W := (D.plan R).working
    have unchanged (Q : PacketRequest m n k b) : Q = Q.withRoom Q.ordinary := by cases Q; rfl
    exact ⟨a, W, W.ordinary, on, same, subset_rfl, subset_rfl, pays R, fun _ => unchanged W⟩

  · intro e
    rw [Subsingleton.elim e 0]
    exact sources
  · intro e
    rw [Subsingleton.elim e 0]
    exact joinless

theorem MeasuredSweptList.scalarInduction
    (law : MeasuredSweptList V near order (fun _ : Fin 1 => FrameAtom.context C))
    (positive : C.tree.array.IsPositive) :
    Nonempty (ScheduledChartInduction V (fun _ => near) order (fun _ : Fin 1 => FrameAtom.context C)) := by
  obtain ⟨H⟩ := law.sourcedScalarInduction positive
  exact ⟨H.toScheduledChartInduction⟩

#print axioms MeasuredSweptList.sourcedScalarInduction
#print axioms MeasuredSweptList.scalarInduction

end Hilbert16.CleanRoom.JointGrowth


namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section Initial

open Hilbert16.OneRateLayers Hilbert16.TerminalAtlas Hilbert16.TerminalAtlas.InitialChartData

variable {D : RealFlagCoordinates F n b} {E : FlagChartExtension D} {free : Set (Space k)}
  {hm : 0 < m} {opened : IsOpen free} {inside : free ⊆ D.freeDomain}

local notation "base" => initialChartCore D hm E free opened inside
local notation "atoms" => (fun _ : Fin 1 => FrameAtom.context base)

/-- The initial ordinary chart has coherence order zero. Its sole
occurrence has only the zero child, so no deletion is required.
Source: `04-calculus.tex:90–139,141–158,662–673`. -/
theorem scheduledChartInduction_initialChart (frame : RootFrame D base)
    (anchors : PacketRegimeWitness base) :
    ∃ (chart : ServedChart base) (room : Set (ComplexSpace n)),
      Nonempty (ScheduledChartInduction chart (fun _ => room) 0 atoms) := by
  obtain ⟨chart, room, law⟩ := measuredSweptList_initialChart frame anchors
  refine ⟨chart, room, law.scalarInduction ?_⟩
  intro sign ν hν
  change (Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b) 1).coeff ν = 0
  rw [Retest.CoefficientArray.coeff_constantHom, if_neg (ne_of_lt hν)]

end Initial

#print axioms scheduledChartInduction_initialChart

end Hilbert16.CleanRoom.Route
