import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AimedFamily
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedAims
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledWindowRecording
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.TrackedTests
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartHistories
import Hilbert16.CleanRoom.Tools.JointLawChartRebase
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
/-! # The recorded admission of an aimed strip

Take the evaluation, growth and domain coverage from the very same
working reply. Recording the members then supplies the selected family,
with its original real targets and the prescribed marked determinations.
Source: `03-separation.tex:91–112,1131–1166,1288–1299`,
`04-calculus.tex:34–77,199–241,704–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {plan : ∀ R, PlannedPacketRequest C R}
  {supply : PacketAvailability C plan}

def ScheduledScalarData.windowReading (P : ScheduledScalarData V.carrier C growth) : WindowReading C :=
  ⟨P.Answer, P.working, P.cuts, P.ordinary, P.reserve, P.reserve_nonnegative⟩

set_option maxHeartbeats 2400000 in
theorem ScheduledScalarData.aimedCohort (P : ScheduledScalarData V.carrier C growth) (a : P.Answer)
    {x : ℕ → Space n} {p : ℕ → Space k} {lead : ℕ → ℝ}
    (X : AimedTests V near (P.admission a) x p lead) :
    ∃ Q : ScheduledWindowCohort P near a 2,
      Q.family = P.reading a X.family ∧ (∀ q, (Q.evaluation q).lift = (X.seed q).lift) ∧
      ∃ far : RateThreshold m,
        (∀ e ∈ far.comparisons, ∃ t ∈ Q.family.threshold.comparisons, e.1 = t.1) ∧
        ∀ q z, (Q.family.test q).InWindow far z.re →
          (Q.family.test q).CoverAt (Q.evaluation q).domain (Q.evaluation q).backgroundRawDomain z := by
  let T := X.tracked
  have strip : ∃ O box, WindowTrackedPath V near X.family O box :=
    ⟨_, _, ⟨T.whole, T.references, T.compact, T.inside, T.range,
      (T.slow.slowAbout _).later T.started, T.ordinary, T.started⟩, T.explicit⟩
  obtain ⟨O, box, tracked⟩ := strip
  let cut := refines_replyReference (P.working a) (P.reserve_nonnegative a)
  obtain ⟨E, bounds, held, lifts, _, coverage⟩ :=
    P.trackedReplyWithCover a tracked X.angular X.taylor V.room le_rfl X.side_power
      (fun q => weakenFlag (X.seed q) cut) X.lifts
  obtain ⟨controls⟩ := familyControls_of_angular held.angular
  let Q : ScheduledWindowCohort P near a 2 :=
    { reference := X.family
      strips := ⟨O, box, tracked⟩
      angular := X.angular
      carried := V.carrier_carries.mpr ⟨T.rulesTo, fun i => (X.side_power i).le, T.references, X.taylor⟩
      flags := X.seed
      marks := X.lifts
      evaluation := E
      bounds := bounds
      tracked := held
      forward := X.forward.clockFree
      clock_split := fun e he => Or.inl (X.clock_free e he)
      controls := controls
      anchors_far := X.recede.congr fun q => (X.working q).symm
      rate_bound := X.speed }
  exact ⟨Q, rfl, lifts, coverage⟩

set_option maxHeartbeats 2400000 in
theorem ScheduledScalarData.recordedAims (P : ScheduledScalarData V.carrier C growth)
    (record : ∀ a : P.Answer, ∀ Q : ScheduledWindowCohort P near a 2,
      ∃ history : ℕ → supply.History, ∀ q, supply.state (history q) = Q.state q) :
    P.windowReading.Aims V near growth supply := by
  intro a x p lead X
  obtain ⟨Q, family, lifts, coverage⟩ := P.aimedCohort a X
  obtain ⟨history, states⟩ := record a Q
  let S := Q.select history states
  refine ⟨S, family, Q.exact_select history states, Q.tracked, ?_, lifts, coverage⟩
  intro R refines L ext
  refine ⟨Q.tracked.labels L (ext.refines.trans refines), fun q => ?_⟩
  change PacketLabelGrowth (supply.state (history q)).family (supply.state (history q)).evaluation L (growth L)
  rw [states q]
  exact (Q.tracked.member q).labels L (ext.refines.trans refines)

#print axioms ScheduledScalarData.aimedCohort
#print axioms ScheduledScalarData.recordedAims

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
