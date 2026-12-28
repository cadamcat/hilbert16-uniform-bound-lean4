import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.PreparedSelectedList
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedAnnouncements
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRoot
import Hilbert16.CleanRoom.Calculus.ScheduledSweptList
import Hilbert16.CleanRoom.Calculus.ScheduledSweptMember
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.Tools.JointLawOperationAdmission
import Hilbert16.TerminalAtlas.InitialChartCore
/-! # The recorded scheduled list of the primitive chart -/

set_option autoImplicit false

open scoped Hilbert16.CleanRoom.MeasuredCalculation

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.TerminalAtlas
open Hilbert16.TerminalAtlas.InitialChartData LaterWordsDraft ReserveDraft

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {E : FlagChartExtension D} {free : Set (Space k)} {hm : 0 < m}
  {opened : IsOpen free} {inside : free ⊆ D.freeDomain}

local notation "K" => initialChartCore D hm E free opened inside
local notation "members" => (fun _ : Fin 1 => FrameAtom.context K)

/-- The primitive list serves its recorded occurrence at the marked frame
whose literal answers pay the announced controls.
Source: `04-calculus.tex:34–77,141–158,223–241,662–673`. -/
theorem scheduledPreparedRecorded_initialChart (frame : RootFrame D K)
    (anchors : PacketRegimeWitness K) :
    ∃ (V : ServedChart K) (near : Set (ComplexSpace n)) (datum : PacketData K)
      (selected : SelectedPreparedList V (fun _ => near) 0 members),
      FrameDatum V datum ∧ datum.coherenceOrder = 0 ∧
      selected.scheduledAnswers.AnnouncesControls ∧ ScheduledPreparedRecorded K (fun _ : Fin 1 => K) := by
  obtain ⟨V, near, datum, selected, atFrame, level, controls, _⟩ :=
    scheduledPreparedListWithControls_initialChart frame anchors
  obtain ⟨_, _, base⟩ := measuredSweptList_initialChart frame anchors
  exact ⟨V, near, datum, selected, atFrame, level, controls, base.recorded (fun _ => subset_rfl)⟩

#print axioms scheduledPreparedRecorded_initialChart

end Hilbert16.CleanRoom.JointGrowth
