import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularPreparedControls
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFixedSeedInside
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedRootRead
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledBoundedRecording
import Hilbert16.CleanRoom.Calculus.ScheduledCalibratedSeeds
import Hilbert16.CleanRoom.Calculus.ScheduledJointTerminal
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalEdge
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalFit
import Hilbert16.CleanRoom.Calculus.ScheduledWindowRecording
import Hilbert16.CleanRoom.Calculus.ScheduledWindowSampler
import Hilbert16.CleanRoom.Calculus.ScheduledWindowStore
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawWindowLiftReference
import Hilbert16.CleanRoom.Tools.JointLawWindowReferenceService
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Separation.SuccessorFamilies
/-! # Sampling the common working cut with its earlier reference

The chosen family retains the strip of the earlier admission and
the exact numerical tests at the working cut. This permits reading
all the companions without choosing another family of columns.
Source: `03-separation.tex:91–112,142–172,1335–1354`,
`04-calculus.tex:34–77,223–241,356–402,505–537,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route.FittedTerminalMember

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.Cleanup
open private ScheduledWindowRecording.castRate from Hilbert16.CleanRoom.Calculus.ScheduledWindowStore

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K}
  {W : PacketRequest m n k b} {reserve : ℝ} {leaves : Set (Space m)} {area : Set (ComplexSpace n)}

variable (M : FittedTerminalMember V C W reserve leaves area)

def HasReference (S : ControlledHistoryFamily M.datum (M.scalar.working M.seed)) : Prop :=
  ∃ Q : ScheduledWindowCohort M.scalar area M.seed M.datum.uniform_forward_anchors.rateConstant,
    Q.family = S.family

def Admitted (S : ControlledHistoryFamily M.datum (M.scalar.working M.seed)) : Prop :=
  M.HasReference S ∧ TerminalStripAt M.chart area M.growth S

set_option maxHeartbeats 3300000 in
theorem sampler (real : RealNeighbourhood V.chart area)
    (backgrounds : WindowBackgroundsIn V.chart area V.order) (within : W.ordinary.larger ⊆ area)
    (ten : 10 ≤ W.taylorOrder) : PreparedBoundedPointLiftOn _ M.Admitted V.mark := by
  let P := M.scalar
  let D := M.datum
  let a := M.seed
  let R := P.admission a
  have room : RealNeighbourhood M.chart.chart area := M.frame.symm ▸ real
  have bg : WindowBackgroundsIn M.chart.chart area M.chart.order := by rw [M.frame, M.order]; exact backgrounds
  have fits : R.ordinary.larger ⊆ area := by
    change (M.scalar.working M.seed).ordinary.larger ⊆ area
    rw [M.common]
    exact within
  have order : 10 ≤ R.taylorOrder := by
    change 10 ≤ (M.scalar.working M.seed).taylorOrder
    rw [M.common]
    exact ten
  obtain ⟨depth, jets, lead, lead0, service⟩ := M.window
  obtain ⟨side, serves⟩ := service R (PacketRequest.SameBeforeCeiling.refl _) (fun _ => le_rfl)
  obtain ⟨depthOrder, s, s0, _, reference⟩ :=
    exists_windowLiftReference_atService room D.regime R fits (minimum := 0) lead0 serves bg
  let record (S : ControlledHistoryFamily D (P.working a)) :=
    M.HasReference S ∧ D.uniform_forward_anchors.certified (P.working a) S
  have registered : ScheduledWindowRecording P area a record := by
    intro Q
    obtain ⟨history, states, certified⟩ := M.register Q
    exact ⟨history, states, ⟨Q, rfl⟩, certified⟩
  obtain ⟨pointOrder, lag, points⟩ := ScheduledWindowRecording.calibrated P a D.regime serves
    lead0 bg fits room order (fun T => record (T.castRate M.rate.symm))
    (ScheduledWindowRecording.castRate M.rate.symm registered)
  refine ⟨max depthOrder pointOrder, side, s + lag, fun j => R.maximumJoinEpsilon j / 4,
    fun j => div_pos (R.maximumJoinEpsilon_positive j) four_pos, ?_⟩
  intro X jet taylor weight angles inside ι A marks controls held carried lifts
  rw [M.carrier] at carried
  have angular : A.InAngularRooms := ⟨controls.angles, held.hard.side, held.hard.rooms⟩
  obtain ⟨B⟩ := reference A (M.chart.carrier_carries.mp carried) ((le_max_left _ _).trans jet)
    ((le_max_left _ _).trans taylor) inside angular held.explicit held.floor
  have seeds := CalibratedWindowSeeds.ofRateEq (record := record) M.rate
    (points B inside weight (fun j => by linarith [angles j]) ((le_max_right _ _).trans jet)
      ((le_max_right _ _).trans taylor) held.buffers held.explicit marks (by rw [M.marks]; exact lifts))
  obtain ⟨Kc, Hc, make⟩ := seeds
  refine ⟨Kc, Hc, fun Lc sign j i z here up low past far => ?_⟩
  obtain ⟨ψ, S, mono, exactS, clock, tracked, bounds, controlled, _, behind, read, earlier, stored⟩ :=
    make (fun _ => Lc) sign j i z here up low (fun _ => past) far
  obtain ⟨O, box, strip, localFit⟩ := bounds.strip
  have clock0 := clockValuesAtMost_of_clockFree clock 0
  exact ⟨ψ, S, mono, ⟨earlier, exactS, stored, clock0, tracked, O, box, strip, localFit⟩, clock0,
    Hilbert16.CleanRoom.WindowTrackedPath.boundedTestStrips strip, controlled, behind, read⟩

#print axioms sampler

end Hilbert16.CleanRoom.Route.FittedTerminalMember
