import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CanonicalFlagSeed
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.InitialChartAnswers
import Hilbert16.CleanRoom.Calculus.LegacyFamilyAdmission
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.OneCeilingFrameDatum
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.PreparedRouteCanonicalRecord
import Hilbert16.CleanRoom.Calculus.PreparedSelectedList
import Hilbert16.CleanRoom.Calculus.RootWideFrame
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedAnnouncements
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawFrameReplyInputs
import Hilbert16.CleanRoom.Tools.JointLawOfListLaw
import Hilbert16.CleanRoom.Tools.JointLawOperationAdmission
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.WeightedCurves.SweptListAnswers
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ActualJetBounds
import Hilbert16.TerminalAtlas.Pending.InitialChartData.RequestGrowth
/-! # The finite-word schedule of the prepared root list -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)}
  {order : ℕ} {members : Fin v → FrameAtom C}

/-- Schedule the exact replies of the selected list, with its working
cuts and its bound for the initial reserves. -/
def SelectedPreparedList.scheduledAnswers (S : SelectedPreparedList V near order members) :
    ReserveDraft.ScheduledPreparedListAnswers V members S.growth :=
  S.answers.toCanonical.schedule S.reserve_bound

#print axioms SelectedPreparedList.scheduledAnswers

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.TerminalAtlas
open Hilbert16.TerminalAtlas.InitialChartData LaterWordsDraft ReserveDraft

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {E : FlagChartExtension D} {free : Set (Space k)} {hm : 0 < m}
  {opened : IsOpen free} {inside : free ⊆ D.freeDomain}

local notation "K" => initialChartCore D hm E free opened inside

/-- At the primitive chart, selecting a finite derivative class uses the
same list and frame datum as the marked window service.
Source: `04-calculus.tex:34–77,141–158,223–241,662–673`. -/
theorem scheduledPreparedList_initialChart (frame : RootFrame D K)
    (anchors : PacketRegimeWitness K) :
    ∃ (V : ServedChart K) (near : Set (ComplexSpace n))
      (selected : SelectedPreparedList V (fun _ => near) 0 (fun _ : Fin 1 => FrameAtom.context K))
      (schedule : ReserveDraft.ScheduledPreparedListAnswers V
        (fun _ : Fin 1 => FrameAtom.context K) selected.growth) (datum : PacketData K),
      schedule = selected.scheduledAnswers ∧ FrameDatum V datum ∧ datum.coherenceOrder = 0 := by
  obtain ⟨V, near, selected, datum, marked, order⟩ := selectedPreparedList_initialChart frame anchors
  exact ⟨V, near, selected, selected.scheduledAnswers, datum, rfl, marked, order⟩

/-- At the primitive chart, the constant list pays unit source precision
before its angles. Its joint law uses the datum of that same marked frame.
Source: `04-calculus.tex:34–77,141–158,223–241,662–673`. -/
theorem scheduledPreparedListWithControls_initialChart (frame : RootFrame D K)
    (anchors : PacketRegimeWitness K) :
    ∃ (V : ServedChart K) (near : Set (ComplexSpace n)) (datum : PacketData K)
      (selected : SelectedPreparedList V (fun _ => near) 0 (fun _ : Fin 1 => FrameAtom.context K)),
      FrameDatum V datum ∧ datum.coherenceOrder = 0 ∧
        selected.scheduledAnswers.AnnouncesControls ∧
        PreparedJointLaw K (fun _ : Fin 1 => FrameAtom.context K) := by
  obtain ⟨V, near, service, one, root, marks, coherence, power, read⟩ := frame.roomService_frame anchors
  have windows := root.chartWindowService (eq_of_heq marks) coherence power.le anchors
  have reads : ReadsAtMarks V.carrier V.mark K :=
    read (fun _ _ _ t _ r => ⟨⟨t, r.contains, rfl⟩, EventuallyEq.rfl⟩) V.carrier
  let answers := constantAnswers V 1
  have finite := initialChart_finiteListLaw service reads 1
  have shape (_e : Fin 1) (Q R : PacketRequest m n k b) (same : Q.SameGrowthShape R) :
      requestGrowthBound E Q = requestGrowthBound E R :=
    requestGrowthBound_sameShape E same
  obtain ⟨datum, atFrame, level, _, _, admissions⟩ :=
    answers.frameDatum_exists_one_withWorkingAdmissions shape 0 rfl anchors 0 (finite.coherent 0)
      service one (roomServicePaths_of_marks reads (finite.marks 0) finite.background_marks)
  let selected := SelectedPreparedList.ofUnreserved finite windows shape answers
    (answers.shortWindows_of_empty (fun _ => rfl))
  refine ⟨V, near, datum, selected, atFrame, level, ?_, jointLaw_zero (finite.jointLaw atFrame admissions level 0)⟩
  apply selected.scheduledAnswers.announcesControls_of_uniform ⟨1, one_pos, V.power, V.room, le_rfl⟩
  intro family a part _ u index on _ ι reference within angular carried A seed lifts δ positive
  exact constantPreparedReplies_atControls V 1 family a index on (subset_univ _) ι reference within angular carried seed lifts δ positive

#print axioms scheduledPreparedList_initialChart
#print axioms scheduledPreparedListWithControls_initialChart

end Hilbert16.CleanRoom.JointGrowth
