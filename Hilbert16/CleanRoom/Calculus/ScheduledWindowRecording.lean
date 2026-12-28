import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.ScheduledCutoffSuccessors
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # Recording a scheduled reply on its own admitted path

The reference strip, before the reserve is spent, identifies the
literal tests whose measured states are to be stored. Only these
tests need to be registered on the chart.
Source: `03-separation.tex:91–112,142–147,1211–1255,1335–1354`;
`04-calculus.tex:34–77,223–241,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.RateFamily
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near box : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {ι : Type}
  {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
  {supply : PacketAvailability C plan} {rate : ℝ}

/-- The family, its selected flags and the common growth estimate all
belong to the same response, down to its cutoff terms. -/
theorem ScheduledScalarData.trackedReplyWithCover (P : ScheduledScalarData V.carrier C growth) (a : P.Answer)
    {B : ControlledPacketTests F b (P.admission a) ι} {O : StripTests n b ι}
    (T : WindowTrackedPath V near B O box) (angular : B.InAngularRooms)
    (taylor : Nonempty (OrdinaryTaylorControl B (P.admission a).taylorOrder))
    {p : ℝ} (low : 2 < p) (high : p ≤ V.power)
    (power : ∀ i, (B.test i).geometry.sidePower = p)
    (seed : ∀ i, PacketFlagEvaluation C ((P.reading a B).test i))
    (lifts : ∀ i, (seed i).lift = V.mark (B.test i).path.freeLog) :
    let A := P.reading a B
    ∃ (E : ∀ i, PacketEvaluation C (A.test i)) (D : DifferentiatedPacketBounds A E),
      WindowTrackedFamily V near growth A E ∧ (∀ i, (E i).lift = (seed i).lift) ∧
        (∀ q : PacketSourceIndex D.toUniformPacketBounds, q.term.mechanism.joinIndex = none) ∧
        ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
          ∀ i (z : ℂ), (A.test i).InWindow H z.re →
            (A.test i).CoverAt (E i).domain (E i).backgroundRawDomain z := by
  let A := P.reading a B
  let fit := refines_replyReference (P.working a) (P.reserve_nonnegative a)
  have carried : V.carrier.Carries B := V.carrier_carries.mpr
    ⟨T.rulesTo, fun i => (power i).trans_le high, T.references, taylor⟩
  obtain ⟨Y, _, cutoffs, family, _, labels, _⟩ := P.reply a ι B angular carried seed
  have tracked : WindowTrackedPath V near A O box :=
    T.of_later (fun _ => rfl) T.ordinary
      (fun i => sub_le_sub_left (le_add_of_nonneg_right (P.reserve_nonnegative a)) (B.test i).workingAnchor)
  have lift (i : ι) : (Y.evaluation i).lift = (seed i).lift := funext fun s => funext fun j => Y.lifts i s j
  have held : WindowTrackedFamily V near growth Y.family Y.evaluation := by
    have strip : WindowTrackedPath V near Y.family O box := family.symm ▸ tracked
    refine ⟨⟨O, box, strip.whole, strip.references, strip.compact, strip.inside, strip.range,
      strip.ordinary, strip.started, strip.slow⟩, strip.explicit, ?_, ?_, ?_,
      ⟨p, low, high, fun i => (Y.side_power i).trans (power i)⟩, labels⟩
    · rw [family]
      exact ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular
    · rw [family]
      exact ordinaryTaylorControl_of_weaken fit (fun _ => rfl) taylor
    · intro i
      rw [lift, ← (Y.same_inputs i).1]
      exact lifts i
  have move (X : ControlledPacketTests F b (P.working a) ι) (same : Y.family = X) :
      ∃ (E : ∀ i, PacketEvaluation C (X.test i)) (D : DifferentiatedPacketBounds X E),
        WindowTrackedFamily V near growth X E ∧ (∀ i, (E i).lift = (seed i).lift) ∧
          (∀ q : PacketSourceIndex D.toUniformPacketBounds, q.term.mechanism.joinIndex = none) ∧
        ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
          ∀ i (z : ℂ), (A.test i).InWindow H z.re →
            (X.test i).CoverAt (E i).domain (E i).backgroundRawDomain z := by
    subst X
    exact ⟨Y.evaluation, Y.bounds, held, lift, cutoffs, Y.threshold, Y.threshold_expressions, Y.seed_coverage⟩
  exact move A family

theorem ScheduledScalarData.trackedReply (P : ScheduledScalarData V.carrier C growth) (a : P.Answer)
    {B : ControlledPacketTests F b (P.admission a) ι} {O : StripTests n b ι}
    (T : WindowTrackedPath V near B O box) (angular : B.InAngularRooms)
    (taylor : Nonempty (OrdinaryTaylorControl B (P.admission a).taylorOrder))
    {p : ℝ} (low : 2 < p) (high : p ≤ V.power)
    (power : ∀ i, (B.test i).geometry.sidePower = p)
    (seed : ∀ i, PacketFlagEvaluation C ((P.reading a B).test i))
    (lifts : ∀ i, (seed i).lift = V.mark (B.test i).path.freeLog) :
    let A := P.reading a B
    ∃ (E : ∀ i, PacketEvaluation C (A.test i)) (D : DifferentiatedPacketBounds A E),
      WindowTrackedFamily V near growth A E ∧ (∀ i, (E i).lift = (seed i).lift) ∧
        ∀ q : PacketSourceIndex D.toUniformPacketBounds, q.term.mechanism.joinIndex = none := by
  obtain ⟨E, D, tracked, lift, charges, _⟩ := P.trackedReplyWithCover a T angular taylor low high power seed lifts
  exact ⟨E, D, tracked, lift, charges⟩

#print axioms ScheduledScalarData.trackedReplyWithCover

/-- A measured family together with its own earlier admission. -/
structure ScheduledWindowCohort (P : ScheduledScalarData V.carrier C growth)
    (near : Set (ComplexSpace n)) (a : P.Answer) (rate : ℝ) where
  reference : ControlledPacketTests F b (P.admission a) ℕ
  strips : ∃ O box, WindowTrackedPath V near reference O box
  angular : reference.InAngularRooms
  carried : V.carrier.Carries reference
  flags : ∀ q, PacketFlagEvaluation C (reference.test q)
  marks : ∀ q, (flags q).lift = V.mark (reference.test q).path.freeLog
  evaluation : ∀ q, PacketEvaluation C ((P.reading a reference).test q)
  bounds : DifferentiatedPacketBounds (P.reading a reference) evaluation
  tracked : WindowTrackedFamily V near growth (P.reading a reference) evaluation
  forward : reference.UniformClockFreeThresholds
  clock_split : ∀ e ∈ reference.threshold.comparisons, e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor
  controls : UniformFamilyControls (P.reading a reference)
  anchors_far : Tendsto (fun q => (reference.test q).workingAnchor) atTop atTop
  rate_bound : ∀ q j u, (reference.test q).geometry.commonStart < u →
    (reference.test q).path.referenceLog j u ≤ rate * (reference.test q).path.rate j u

namespace ScheduledWindowCohort

variable {P : ScheduledScalarData V.carrier C growth} {a : P.Answer} (Q : ScheduledWindowCohort P near a rate)

abbrev family := P.reading a Q.reference

def state (q : ℕ) : PacketPathState C :=
  ⟨P.working a, Q.family.reindex (fun _ => q), fun _ => Q.evaluation q, Q.bounds.reindex (fun _ => q)⟩

/-- The selected histories keep the physical inputs and evaluations,
including the exact lifts on the requested strips. -/
def select (history : ℕ → supply.History) (states : ∀ q, supply.state (history q) = Q.state q) :
    SelectedHistoryFamily supply rate (P.working a) where
  family := Q.family
  evaluation := Q.evaluation
  bounds := Q.bounds
  history := history
  request q := congrArg PacketPathState.request (states q)
  tests q := by rw [states]; rfl
  lifts q := by rw [states]; rfl
  forward := fun H free names extra low => Q.forward H free names extra
    (low.trans (add_le_add_left (le_add_of_nonneg_right (P.reserve_nonnegative a)) _))
  clock_split := Q.clock_split
  controls := Q.controls
  anchors_far := Q.anchors_far
  rate := fun q j u past => Q.rate_bound q j u (((Q.reference.test q).commonStart_le_weakenCut
    (refines_replyReference (P.working a) (P.reserve_nonnegative a))).trans_lt past)

theorem exact_select (history : ℕ → supply.History) (states : ∀ q, supply.state (history q) = Q.state q) :
    (Q.select history states).Exact := fun q => ⟨Q.bounds.reindex (fun _ => q), states q⟩

end ScheduledWindowCohort

def ScheduledWindowRecording (P : ScheduledScalarData V.carrier C growth)
    (near : Set (ComplexSpace n)) (a : P.Answer)
    (record : SelectedHistoryFamily supply rate (P.working a) → Prop) : Prop :=
  ∀ Q : ScheduledWindowCohort P near a rate, ∃ (history : ℕ → supply.History)
    (states : ∀ q, supply.state (history q) = Q.state q), record (Q.select history states)

#print axioms ScheduledScalarData.trackedReply
#print axioms ScheduledWindowCohort.exact_select

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
