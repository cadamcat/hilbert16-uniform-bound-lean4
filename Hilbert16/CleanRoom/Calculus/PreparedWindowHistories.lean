import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.PreparedWindowTracking
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
/-! # Prepared histories on bounded ordinary strips

The bounded family uses the same individual scalar states as the
original datum. The probes and real aimed families use those states as
well. The point samples keep their tests when the scalar is read on a
rate-only threshold.
Source: `03-separation.tex:91–112,142–172,1131–1166,1288–1299,1335–1392`;
`04-calculus.tex:46–77,223–241,695–817`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.OwnAnswers

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open Hilbert16.CleanRoom.RateFamily

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near U : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}
  {P : OwnAnswers V growth} {service : RoomService V near} {regime : PacketRegimeWitness C}
  {within : P.FirstRoomsIn service}

local notation "H" => (P.windowTrackedHistories service regime within)

/-- The original real probes and aims remain certified on the same
history states with bounded-strip admission. -/
theorem windowHistories_probesAndAims : (H).ProbesAndAims := by
  obtain ⟨probes, aims⟩ := trackedHistories_probesAndAims (P := P) (S := service) (regime := regime) (within := within)
  constructor
  · intro K compact nbhd A d M R₀ joins
    obtain ⟨room, opened, centre, through⟩ := probes K compact nbhd A d M R₀ joins
    refine ⟨room, opened, centre, fun t here constraint => ?_⟩
    obtain ⟨R₁, R, S, targets, lead, grows, refines, empty, fits, small, nonneg, far, anchored, ordinary, input,
      lift, nearby, plane, ⟨a, working, held⟩, labels, profile, index⟩ := through t here constraint
    exact ⟨R₁, R, S, targets, lead, grows, refines, empty, fits, small, nonneg, far, anchored, ordinary, input,
      lift, nearby, plane, ⟨a, working, held.window⟩, labels, profile, index⟩
  · intro d M R targets constraint
    obtain ⟨σ, lead, S, strict, nonneg, far, anchored, input, lift, strip, plane, ⟨a, working, held⟩, labels, profile⟩ :=
      aims d M R targets constraint
    exact ⟨σ, lead, S, strict, nonneg, far, anchored, input, lift, strip, plane, ⟨a, working, held.window⟩, labels, profile⟩

/-- Select the exact bounded history states on the prescribed scalar
answer, retaining the admissible compact box within `U`. -/
theorem exists_windowHistoryOnRates (a : P.answers.Answer)
    {B : ControlledPacketTests F b (P.answers.working a) ℕ} {E : ∀ q, PacketEvaluation C (B.test q)}
    (held : WindowTrackedFamily V U growth B E) (fits : U ⊆ near)
    (forward : B.UniformClockFreeThresholds) (controls : UniformFamilyControls B)
    (anchors : Tendsto (fun q => (B.test q).workingAnchor) atTop atTop)
    (rate : ∀ q (j : Fin m) (u : ℝ), (B.test q).geometry.commonStart < u →
      (B.test q).path.referenceLog j u ≤ 2 * (B.test q).path.rate j u) :
    ∃ T : SelectedHistoryFamily (H).supply (H).rate (P.answers.working a),
      ∃ same : T.family = rateFamily B, T.Exact ∧ (H).certified (P.answers.working a) T ∧
        WindowTrackedFamily V U growth T.family T.evaluation ∧ ClockValuesAtMost T.family.threshold 0 ∧
        ∀ q, (T.evaluation q).lift = (E q).lift := by
  let Br := rateFamily B
  obtain ⟨E', bounds, tracked, lifts, _⟩ := held.exists_evaluation_on_rates P.answers a
  have forwardR : Br.UniformClockFreeThresholds := fun G clock names s paid =>
    forward G clock (RateFamily.listed names) s paid
  have rateOnly e (h : e ∈ Br.threshold.comparisons) : e.1.ClockFree := (rateGapThreshold_shape B h).1.clockFree
  have controlsR : UniformFamilyControls Br :=
    ⟨controls.start, controls.start_bound, controls.path_bound, controls.polylogPower, controls.polylog_bound,
      controls.bufferPower, controls.buffer_bound, controls.sideWeight, controls.side_weight_bound,
      controls.epsilon, controls.epsilon_positive, controls.epsilon_fixed⟩
  let T := selectWindowTracked service regime within a bounds (tracked.mono fits) forwardR
    (fun e h => Or.inl (rateOnly e h)) controlsR anchors rate
  exact ⟨T, rfl, fun q => ⟨bounds.reindex (fun (_ : Unit) => q), rfl⟩, ⟨a, rfl, tracked.mono fits⟩, tracked,
    clockValuesAtMost_of_clockFree rateOnly 0, lifts⟩

#print axioms windowHistories_probesAndAims
#print axioms exists_windowHistoryOnRates

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
