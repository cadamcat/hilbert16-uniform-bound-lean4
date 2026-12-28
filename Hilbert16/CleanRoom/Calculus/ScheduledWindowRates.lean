import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeRateReply
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledWindowRecording
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.RequestRooms.AngularRooms
/-! # Rate estimates for the selected scalar on the original tests

Read the cutoff terms on the rate and gap subfamily, then keep
those terms as the comparisons of the original path are restored.
Source: `03-separation.tex:91–112,1335–1354`; `04-calculus.tex:42–77`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.Separation
open Hilbert16.CleanRoom.RateFamily

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near box : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {ι : Type}

theorem ScheduledScalarData.trackedRates (P : ScheduledScalarData V.carrier C growth) (a : P.Answer)
    {B : ControlledPacketTests F b (P.admission a) ι} {O : StripTests n b ι}
    (T : WindowTrackedPath V near B O box) (angular : B.InAngularRooms)
    (taylor : Nonempty (OrdinaryTaylorControl B (P.admission a).taylorOrder))
    {p : ℝ} (low : 2 < p) (high : p ≤ V.power)
    (power : ∀ i, (B.test i).geometry.sidePower = p)
    (seed : ∀ i, PacketFlagEvaluation C ((P.reading a B).test i))
    (lifts : ∀ i, (seed i).lift = V.mark (B.test i).path.freeLog) :
    let A := P.reading a B
    ∃ (E : ∀ i, PacketEvaluation C (A.test i)) (D : DifferentiatedPacketBounds (rateFamily A) E),
      WindowTrackedFamily V near growth A E ∧ (∀ i, (E i).lift = (seed i).lift) ∧
        (∀ L, L.Refines (P.working a) → PacketLabelGrowth (rateFamily A) E L (growth L)) ∧
        CommonFar A D.threshold ∧
        ∀ q : PacketSourceIndex (RateFamily.bounds D).toUniformPacketBounds, q.term.mechanism.joinIndex = none := by
  let A := P.reading a B
  have tracked : WindowTrackedPath V near (rateFamily B) O box :=
    T.of_later (fun _ => rfl) T.ordinary (fun _ => le_rfl)
  let fit := refines_replyReference (P.working a) (P.reserve_nonnegative a)
  have read (X : ControlledPacketTests F b (P.working a) ι) (eq : P.reading a (rateFamily B) = X) :
      ∃ (E : ∀ i, PacketEvaluation C (X.test i)) (D : DifferentiatedPacketBounds X E),
        WindowTrackedFamily V near growth X E ∧ (∀ i, (E i).lift = (seed i).lift) ∧
          ∀ q : PacketSourceIndex D.toUniformPacketBounds, q.term.mechanism.joinIndex = none := by
    subst X
    exact P.trackedReply a tracked angular taylor low high power seed lifts
  obtain ⟨E, D, held, same, cutoffs⟩ := read (rateFamily A) (RateFamily.weaken_eq B fit rfl)
  refine ⟨E, D, ⟨held.strips, held.explicit, held.angular, held.taylor, held.lifts, held.power,
    fun L fits => RateFamily.growth (held.labels L fits)⟩, same, held.labels, rates D.threshold_expressions, ?_⟩
  intro q
  exact cutoffs ⟨q.member, q.sign, q.band, q.atom, q.requested, q.word, q.word_requested, q.direction, q.index⟩

#print axioms ScheduledScalarData.trackedRates

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
