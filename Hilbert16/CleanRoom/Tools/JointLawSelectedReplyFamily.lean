import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ResponseRateWindow
import Hilbert16.CleanRoom.Tools.JointLawReplyCommonShift
/-! # Selected histories on a numerical reply family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Filter

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {A : ControlledPacketTests F b R ℕ} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- Use the selected bounded histories after the reply with the same
comparison expressions. Each new working anchor is at least the input
anchor, so recession and the uniform clock-free forward comparisons
pass to the returned family.
Source: 03-separation.tex:91–112,1211–1287,1335–1392; 04-calculus.tex:46–77,95–122. -/
def selectedHistoryFamilyOnReply {plan : ∀ Q, PlannedPacketRequest C Q}
    {V : PacketAvailability C plan} {rate : ℝ} (O : FlagPacketResponse A seed) (keeps : O.KeepsJoins)
    (history : ℕ → V.History) (request : ∀ q, (V.state (history q)).request = R)
    (tests : ∀ q, HEq ((V.state (history q)).family.test ()) (O.family.test q))
    (lifts : ∀ q, ((V.state (history q)).evaluation ()).lift = (O.evaluation q).lift)
    (forward : A.UniformClockFreeThresholds)
    (clock : ∀ e ∈ A.threshold.comparisons, e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor)
    (geometry : UniformFamilyControls A)
    (anchors : Tendsto (fun q => (A.test q).workingAnchor) atTop atTop)
    (rates : ∀ q (j : Fin m) (u : ℝ), (A.test q).geometry.commonStart < u →
      (A.test q).path.referenceLog j u ≤ rate * (A.test q).path.rate j u) :
    SelectedHistoryFamily V rate R where
  family := O.family
  evaluation := O.evaluation
  bounds := O.bounds
  history := history
  request := request
  tests := tests
  lifts := lifts
  forward := Hilbert16.CleanRoom.FlagPacketResponse.uniformClockFreeThresholds O forward
  clock_split := by
    intro e present
    obtain ⟨f, member, same⟩ := O.family_threshold_expressions e present
    rw [same]
    exact clock f member
  controls := {
    start := geometry.start
    start_bound := fun q => (O.family.test q).geometry_backstep.le.trans
      ((le_max_right _ _).trans (le_max_left _ _))
    path_bound := fun q => ((O.family.test q).path_backstep).trans (le_max_left _ _)
    polylogPower := O.family.polylogBound
    polylog_bound := O.family.polylog_bound
    bufferPower := O.family.bufferBound
    buffer_bound := O.family.buffer_bound
    sideWeight := geometry.sideWeight
    side_weight_bound := fun q => (O.side_weight q).le.trans (geometry.side_weight_bound q)
    epsilon := geometry.epsilon
    epsilon_positive := geometry.epsilon_positive
    epsilon_fixed := fun q j => (keeps.1 q j).trans (geometry.epsilon_fixed q j) }
  anchors_far := tendsto_atTop_mono (fun q =>
    Hilbert16.CleanRoom.FlagPacketResponse.workingAnchor_le_of_domain O q) anchors
  rate := by
    intro q j u past
    change (O.family.test q).geometry.commonStart < u at past
    have after := Hilbert16.CleanRoom.FlagPacketResponse.workingAnchor_le_of_domain O q
    have starts : (A.test q).geometry.commonStart ≤ (O.family.test q).geometry.commonStart := by
      rw [(A.test q).geometry_backstep, (O.family.test q).geometry_backstep]
      exact sub_le_sub_right after _
    change (O.family.test q).path.referenceLog j u ≤ rate * (O.family.test q).path.rate j u
    unfold FreePath.rate
    rw [← (O.same_inputs q).2.1]
    exact rates q j u (starts.trans_lt past)

#print axioms selectedHistoryFamilyOnReply

end Hilbert16.CleanRoom.JointGrowth
