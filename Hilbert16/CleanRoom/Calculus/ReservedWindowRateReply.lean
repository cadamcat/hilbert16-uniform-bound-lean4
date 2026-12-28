import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.ReservedWindowAdmissionReply
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.RequestRooms.AngularRooms
/-! # Rate and gap comparisons of the literal prepared reply -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.RateFamily

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near box : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {ι : Type}

/-- Restrict the numerical comparison list at admission and then read
the same physical working tests. Both the family threshold and its
reply's bound threshold now use rates and gaps.
Source: `03-separation.tex:91–112,1335–1392`; `04-calculus.tex:42–77`. -/
theorem WindowTrackedPath.reply_onAdmissionRates (P : PreparedScalarAnswers V.carrier C growth) (a : P.Answer)
    {B : ControlledPacketTests F b (P.admission a) ι} {O : StripTests n b ι}
    (T : WindowTrackedPath V near B O box) (angular : B.InAngularRooms)
    (taylor : Nonempty (OrdinaryTaylorControl B (P.admission a).taylorOrder))
    {p : ℝ} (low : 2 < p) (high : p ≤ V.power)
    (power : ∀ i, (B.test i).geometry.sidePower = p)
    (seed : ∀ i, PacketFlagEvaluation C ((P.reading a B).test i))
    (lifts : ∀ i, (seed i).lift = V.mark (B.test i).path.freeLog) :
    let A := P.reading a (rateFamily B)
    ∃ Y : FlagPacketResponse A seed,
      Y.family = A ∧ WindowTrackedFamily V near growth Y.family Y.evaluation ∧
      Y.family.threshold.ClockFree ∧ Y.bounds.threshold.ClockFree := by
  let Br := rateFamily B
  have tracked : WindowTrackedPath V near Br O box := T.of_later (fun _ => rfl) T.ordinary (fun _ => le_rfl)
  have rooms : Br.InAngularRooms := angular
  have bounds : Nonempty (OrdinaryTaylorControl Br (P.admission a).taylorOrder) := taylor
  obtain ⟨Y, family, held, _, _⟩ :=
    WindowTrackedPath.reply_atAdmission P a tracked rooms bounds low high power seed lifts
  have allRates : ∀ e ∈ (P.reading a Br).threshold.comparisons, RateGapExpression e.1 :=
    fun e h => (rateGapThreshold_shape B h).1
  have familyRates : ∀ e ∈ Y.family.threshold.comparisons, RateGapExpression e.1 := by
    rw [family]
    exact allRates
  have boundRates : ∀ e ∈ Y.bounds.threshold.comparisons, RateGapExpression e.1 := by
    intro e he
    obtain ⟨s, hs, equal⟩ := Y.bounds.threshold_expressions e he
    rw [equal]
    exact familyRates s hs
  exact ⟨Y, family, held, fun e h => (familyRates e h).clockFree, fun e h => (boundRates e h).clockFree⟩

#print axioms WindowTrackedPath.reply_onAdmissionRates

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
