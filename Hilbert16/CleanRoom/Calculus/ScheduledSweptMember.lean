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
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularInitialPrecision
import Hilbert16.CleanRoom.Calculus.CanonicalFlagSeed
import Hilbert16.CleanRoom.Calculus.FiniteListCopies
import Hilbert16.CleanRoom.Calculus.InitialChartAnswers
import Hilbert16.CleanRoom.Calculus.InitialWindowPreparation
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ReservedWindowFrameLead
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.RootWideFrame
import Hilbert16.CleanRoom.Calculus.RootWindowFrameData
import Hilbert16.CleanRoom.Calculus.ScheduledClassBase
import Hilbert16.CleanRoom.Calculus.ScheduledClassSingleton
import Hilbert16.CleanRoom.Calculus.ScheduledListRuleReply
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledSweptList
import Hilbert16.CleanRoom.Calculus.ScheduledUnreservedClasses
import Hilbert16.CleanRoom.Calculus.SweptRecordedMember
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.Tools.JointLawLocalWindowLift
import Hilbert16.CleanRoom.WeightedCurves.SweptListAnswers
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ActualJetBounds
import Hilbert16.TerminalAtlas.Pending.InitialChartData.RequestGrowth
/-! # The measured list on a selected primitive or assembled scalar -/

set_option autoImplicit false

open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.TerminalAtlas
open Hilbert16.TerminalAtlas.InitialChartData LaterWordsDraft

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)} {order : ℕ}
  {Y : Fin v → FrameAtom C}

/-- Select an occurrence as the new context. The same estimates retain
their lower bound for each reading of the selected scalar.
Source: `04-calculus.tex:95–127,223–241,662–673,1107–1144`. -/
theorem MeasuredSweptList.singleton (law : MeasuredSweptList V near order Y)
    (p : Fin v) (covers : C.realDomain ⊆ (Y p).core.realDomain)
    (regime : PacketRegimeWitness (Y p).core) :
    MeasuredSweptList (V.toMember (Y p) (law.finite.inside p)) near order
      (fun _ : Fin 1 => (Y p).toMember (Y p)) := by
  let index : Fin 1 → Fin v := fun _ => p
  have inside := law.finite.inside p
  have finite := law.finite.toMember p inside (fun i => (law.finite.inside i).trans covers)
  obtain ⟨G, shape, answers, short, initial, later⟩ := law.selected
  refine ⟨finite.comap index, law.one, law.windows, law.backgroundJets, law.common,
    ⟨regime⟩, ⟨0, rfl⟩, fun _ => G p, fun _ => shape p,
    (answers.toMember (Y p) inside).comap index, (short.toMember (Y p) inside).comap index,
    answers.measuredInitial_singleton p inside initial, answers.measuredLater_singleton p inside later⟩

theorem MeasuredSweptList.recordedSingleton (law : MeasuredSweptList V near order Y)
    (p : Fin v) (covers : C.realDomain ⊆ (Y p).core.realDomain)
    (regime : PacketRegimeWitness (Y p).core) :
    ScheduledPreparedRecorded (Y p).core (fun _ : Fin 1 => (Y p).core) :=
  (law.singleton p covers regime).recorded (fun _ => subset_rfl)

variable {D : RealFlagCoordinates F n b} {E : FlagChartExtension D} {free : Set (Space k)} {hm : 0 < m}
  {opened : IsOpen free} {inside : free ⊆ D.freeDomain}

local notation "K" => initialChartCore D hm E free opened inside

/-- The constant context of a primitive library starts at unit source
precision for every short column and every choice of angles.
Source: `04-calculus.tex:34–77,141–158,223–241,662–673`. -/
theorem measuredSweptList_initialChart (frame : RootFrame D K)
    (anchors : PacketRegimeWitness K) :
    ∃ (V : ServedChart K) (near : Set (ComplexSpace n)),
      MeasuredSweptList V near 0 (fun _ : Fin 1 => FrameAtom.context K) := by
  obtain ⟨V, first, service, one, root, marks, coherence, power, read⟩ := frame.roomService_frame anchors
  have windows := root.chartWindowService (eq_of_heq marks) coherence power.le anchors
  have reads : ReadsAtMarks V.carrier V.mark K :=
    read (fun _ _ _ t _ r => ⟨⟨t, r.contains, rfl⟩, EventuallyEq.rfl⟩) V.carrier
  obtain ⟨room, depth, real, backgrounds, served⟩ := root.windowServicesAndBackgrounds anchors
  let near := first ∩ room
  have openedNear : IsOpen near := service.neighbourhood.opened.inter real.opened
  have germ : Hilbert16.Blueprint.complexify b ∈ near := ⟨service.neighbourhood.contains, real.contains⟩
  have common (p : ℝ) (low : 2 < p) (high : p ≤ V.power) (Q : PacketRequest m n k b) :
      WindowServesRoomsWith V.chart V.mark V.order p near depth (9 + Q.jetOrder + Q.taylorOrder) Q := by
    obtain ⟨lead, lead0, serve⟩ := served p low.le (high.trans power.le) Q
    refine ⟨lead, lead0, fun W same angles => ?_⟩
    obtain ⟨side, paid⟩ := serve W same angles
    rw [← eq_of_heq marks, ← coherence] at paid
    exact ⟨side, paid.raiseLead le_rfl inter_subset_right⟩
  let answers := constantAnswers V 1
  refine ⟨V, near, initialChart_finiteListLaw (service.mono openedNear germ inter_subset_left) reads 1,
    one.mono inter_subset_left, windows, (fun J => (backgrounds J).on_subset inter_subset_right), ⟨depth, common⟩,
    ⟨anchors⟩, ⟨0, rfl⟩,
    fun _ => requestGrowthBound E, fun _ _ _ same => requestGrowthBound_sameShape E same,
    answers, answers.shortWindows_of_empty (fun _ => rfl), answers.measured_of_uniform one_pos ?_ ?_⟩
  · intro a u index on ι A _ _ seed _ δ _
    exact constantAnswers_shortReply_withPrecision V 1 a index on A seed δ _
  · intro W P R some on extension
    obtain ⟨next, active, each, joins, room, jet, taylor⟩ := constantLater W P R some on extension
    exact ⟨next, ⟨active, each, joins, room⟩, jet, taylor⟩

#print axioms MeasuredSweptList.singleton
#print axioms MeasuredSweptList.recordedSingleton
#print axioms measuredSweptList_initialChart

end Hilbert16.CleanRoom.JointGrowth
