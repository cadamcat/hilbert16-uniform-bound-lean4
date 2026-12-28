import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularPreparedNativeWindowDatum
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.ReservedPreparedWordValues
import Hilbert16.CleanRoom.Calculus.ReservedWindowAnchorStates
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSourceLayer
import Hilbert16.CleanRoom.Calculus.ScheduledWindowRecording
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.TrackedTests
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
/-! # The recorded strip of a prepared frame

At an allowed cap the frame records every admitted family of the
matching working request. The histories use its original tests,
marks and differentiated bounds, including on smaller strip boxes.
Source: `03-separation.tex:91–112,142–147,191–205,1211–1255,1335–1354`;
`04-calculus.tex:34–77,223–241,505–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup.PreparedWindowWordFrame

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}
  (P : PreparedWindowWordFrame C growth)

private theorem trackedState (a : P.answers.Answer) {R : PacketRequest m n k b}
    (exact : P.answers.working a = R)
    {A : ControlledPacketTests F b R ℕ} {E : ∀ q, PacketEvaluation C (A.test q)}
    (bounds : DifferentiatedPacketBounds A E) (tracked : WindowTrackedFamily P.chart P.near growth A E)
    (q : ℕ) :
    ∃ t : PreparedTrackedState P.near P.answers, t.state =
      ⟨R, A.reindex (fun _ => q), fun _ => E q, bounds.reindex (fun _ => q)⟩ := by
  subst R
  exact ⟨⟨a, A.reindex (fun _ => q), fun _ => E q, bounds.reindex (fun _ => q),
    (tracked.member q).members⟩, rfl⟩

private theorem represents
    {plan : ∀ R, PlannedPacketRequest C R} (supply : PacketAvailability C plan)
    (eq : (fun R => (P.answers.cuts (P.first R)).plan (P.paid R)) = plan)
    (heq : HEq (P.answers.windowHistoryStates P.first P.paid P.joins P.service P.regime P.within P.below).availability supply) :
    (∀ s : PreparedTrackedState P.near P.answers, ∃ t, supply.state t = s.state) ∧
      ∀ t, ∃ s : PreparedTrackedState P.near P.answers, supply.state t = s.state := by
  subst plan
  cases eq_of_heq heq
  exact ⟨fun s => ⟨s, rfl⟩, fun s => ⟨s, rfl⟩⟩

theorem datumCarried (carrier : P.datum.carrier = P.chart.carrier) :
    CarriedHistories P.datum P.datum.availability := by
  intro t
  obtain ⟨h, state⟩ := (P.represents P.datum.availability P.planEq P.supplyEq).2 t
  rw [state, carrier]
  obtain ⟨O, box, tracked⟩ := h.held.strips
  obtain ⟨p, _, high, power⟩ := h.held.power
  exact ⟨h.held.rules (), (power ()).trans_le high, tracked.references ()⟩

theorem recordsChosen {B : ScheduledScalarData P.chart.carrier C growth} {x : B.Answer}
    {area : Set (ComplexSpace n)} (inside : area ⊆ P.near)
    (a : P.answers.Answer) (same : P.answers.working a = B.working x) :
    ScheduledWindowRecording B area x (P.datum.uniform_forward_anchors.certified (B.working x)) := by
  intro Q
  have tracked : WindowTrackedFamily P.chart P.near growth Q.family Q.evaluation := by
    refine ⟨?_, Q.tracked.explicit, Q.tracked.angular, Q.tracked.taylor, Q.tracked.lifts,
      Q.tracked.power, Q.tracked.labels⟩
    obtain ⟨O, box, whole, refs, compact, within, rest⟩ := Q.tracked.strips
    exact ⟨O, box, whole, refs, compact, within.trans inside, rest⟩
  have existsHistory (i : ℕ) : ∃ t, P.datum.availability.state t = Q.state i := by
    obtain ⟨s, state⟩ := P.trackedState a same Q.bounds tracked i
    obtain ⟨t, saved⟩ := (P.represents P.datum.availability P.planEq P.supplyEq).1 s
    exact ⟨t, saved.trans state⟩
  choose h state using existsHistory
  exact ⟨h, state, (P.certify _ _).mpr ⟨a, same, tracked⟩⟩

#print axioms datumCarried
#print axioms recordsChosen

end Hilbert16.CleanRoom.Cleanup.PreparedWindowWordFrame
