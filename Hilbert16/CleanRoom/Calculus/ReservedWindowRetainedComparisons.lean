import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeRateReply
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.ReservedWindowRateReply
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.RequestRooms.AngularRooms
/-! # The retained comparisons of the literal reading -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.RateFamily

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near box : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {ι : Type}

/-- Read the actual prepared reply on rates and gaps, then retain the
comparison list of the original literal tests. Their evaluated functions
and marks are the same in both views.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:42–77,223–241`. -/
theorem WindowTrackedPath.exists_evaluation_atAdmission
    (P : PreparedScalarAnswers V.carrier C growth) (a : P.Answer)
    {B : ControlledPacketTests F b (P.admission a) ι} {O : StripTests n b ι}
    (T : WindowTrackedPath V near B O box) (angular : B.InAngularRooms)
    (taylor : Nonempty (OrdinaryTaylorControl B (P.admission a).taylorOrder))
    {p : ℝ} (low : 2 < p) (high : p ≤ V.power)
    (power : ∀ i, (B.test i).geometry.sidePower = p)
    (seed : ∀ i, PacketFlagEvaluation C ((P.reading a B).test i))
    (lifts : ∀ i, (seed i).lift = V.mark (B.test i).path.freeLog) :
    let A := P.reading a B
    ∃ (E : ∀ i, PacketEvaluation C (A.test i)) (D : DifferentiatedPacketBounds (rateFamily A) E),
      WindowTrackedFamily V near growth A E ∧
        (∀ i, (E i).lift = (seed i).lift) ∧
        (∀ L, L.Refines (P.working a) → PacketLabelGrowth (rateFamily A) E L (growth L)) ∧
        CommonFar A D.threshold := by
  let A := P.reading a B
  obtain ⟨Y, equal, held, _, _⟩ :=
    WindowTrackedPath.reply_onAdmissionRates P a T angular taylor low high power seed lifts
  have family : Y.family = rateFamily A :=
    equal.trans (RateFamily.weaken_eq B (refines_replyReference (P.working a) (P.reserve_nonnegative a)) rfl)
  have read (X : ControlledPacketTests F b (P.working a) ι) (same : Y.family = X) :
      ∃ (E : ∀ i, PacketEvaluation C (X.test i)) (D : DifferentiatedPacketBounds X E),
        WindowTrackedFamily V near growth X E ∧ ∀ i, (E i).lift = (seed i).lift := by
    subst X
    exact ⟨Y.evaluation, Y.bounds, held, fun i => funext fun sign => funext fun j => Y.lifts i sign j⟩
  obtain ⟨E, D, tracked, same⟩ := read (rateFamily A) family
  exact ⟨E, D, ⟨tracked.strips, tracked.explicit, tracked.angular, tracked.taylor, tracked.lifts,
    tracked.power, fun L paid => RateFamily.growth (tracked.labels L paid)⟩,
    same, tracked.labels, rates D.threshold_expressions⟩

#print axioms WindowTrackedPath.exists_evaluation_atAdmission

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
