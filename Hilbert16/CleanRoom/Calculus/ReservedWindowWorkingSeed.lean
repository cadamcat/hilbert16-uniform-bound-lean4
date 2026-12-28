import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.ReservedWindowAnchorStates
import Hilbert16.CleanRoom.Calculus.ReservedWindowCertifiedReading
import Hilbert16.CleanRoom.Calculus.ReservedWindowRateReply
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartRebase
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.RequestRooms.AngularRooms
/-! # Exact working histories at the literal prepared reply -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.CleanRoom.RateFamily

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀}
  {V : ServedChart C} {near box : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}
  {W : PacketRequest m n k b}

/-- A history store can record the literal state of a prepared scalar
answer while keeping its own continuation and anchor choices. -/
structure PreparedHistoryEmbedding (P : PreparedScalarAnswers V.carrier C growth)
    (near : Set (ComplexSpace n)) {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    (availability : PacketAvailability C plan) where
  history : PreparedTrackedState near P → availability.History
  state : ∀ h, availability.state (history h) = h.state

/-- A family read at one prepared answer, before selecting its history
handles. Its tests and estimates are the literal working reply. -/
structure PreparedWindowCohort (P : PreparedScalarAnswers V.carrier C growth)
    (near : Set (ComplexSpace n)) (a : P.Answer) (rate : ℝ) where
  family : ControlledPacketTests F b (P.working a) ℕ
  evaluation : ∀ q, PacketEvaluation C (family.test q)
  bounds : DifferentiatedPacketBounds family evaluation
  tracked : WindowTrackedFamily V near growth family evaluation
  forward : family.UniformClockFreeThresholds
  clock_split : ∀ e ∈ family.threshold.comparisons, e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor
  controls : UniformFamilyControls family
  anchors_far : Tendsto (fun q => (family.test q).workingAnchor) atTop atTop
  rate_bound : ∀ q j u, (family.test q).geometry.commonStart < u →
    (family.test q).path.referenceLog j u ≤ rate * (family.test q).path.rate j u

namespace PreparedWindowCohort

variable {P : PreparedScalarAnswers V.carrier C growth} {a : P.Answer} {rate : ℝ}
  (Q : PreparedWindowCohort P near a rate)
  {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
  {availability : PacketAvailability C plan}

/-- The literal state of a single member of the measured reply. -/
def member (q : ℕ) : PreparedTrackedState near P :=
  ⟨a, Q.family.reindex (fun _ => q), fun _ => Q.evaluation q,
    Q.bounds.reindex (fun _ => q), (Q.tracked.member q).members⟩

/-- Choose the histories together, on a cofinal selection of the same
native family when the chart's certificate needs one. -/
def select (history : ℕ → availability.History)
    (states : ∀ q, availability.state (history q) = (Q.member q).state) :
    SelectedHistoryFamily availability rate (P.working a) where
  family := Q.family
  evaluation := Q.evaluation
  bounds := Q.bounds
  history := history
  request q := congrArg PacketPathState.request (states q)
  tests q := by rw [states]; rfl
  lifts q := by rw [states]; rfl
  forward := Q.forward
  clock_split := Q.clock_split
  controls := Q.controls
  anchors_far := Q.anchors_far
  rate := Q.rate_bound

theorem select_exact (history : ℕ → availability.History)
    (states : ∀ q, availability.state (history q) = (Q.member q).state) :
    (Q.select history states).Exact := fun q => ⟨Q.bounds.reindex (fun _ => q), states q⟩

theorem select_growthAt (history : ℕ → availability.History)
    (states : ∀ q, availability.state (history q) = (Q.member q).state) :
    (Q.select history states).GrowthAt (P.working a) growth := by
  intro L hL
  refine ⟨Q.tracked.labels L hL.refines, fun q => ?_⟩
  change PacketLabelGrowth (availability.state (history q)).family
    (availability.state (history q)).evaluation L (growth L)
  rw [states]
  exact (Q.tracked.member q).labels L hL.refines

end PreparedWindowCohort

/-- Record one family at the selected answer with its native receipt. -/
def PreparedWindowRecording (P : PreparedScalarAnswers V.carrier C growth)
    (near : Set (ComplexSpace n)) (a : P.Answer) {rate : ℝ}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {availability : PacketAvailability C plan}
    (record : SelectedHistoryFamily availability rate (P.working a) → Prop) : Prop :=
  ∀ Q : PreparedWindowCohort P near a rate,
    ∃ (history : ℕ → availability.History) (states : ∀ q, availability.state (history q) = (Q.member q).state),
      record (Q.select history states)

/-- A fixed store records each member under the same answer. -/
theorem PreparedHistoryEmbedding.recording {P : PreparedScalarAnswers V.carrier C growth}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {availability : PacketAvailability C plan} (embed : PreparedHistoryEmbedding P near availability)
    (a : P.Answer) {rate : ℝ} :
    PreparedWindowRecording P near a (fun S : SelectedHistoryFamily availability rate (P.working a) =>
      ∀ q, ∃ h : PreparedTrackedState near P, h.answer = a ∧ S.history q = embed.history h) := by
  intro Q
  exact ⟨fun q => embed.history (Q.member q), fun q => embed.state (Q.member q), fun q => ⟨Q.member q, rfl, rfl⟩⟩

set_option maxHeartbeats 4500000 in
/-- The selected admission supplies an exact seed on the literal working
request. The paths, independent inputs and selected marks at points past
its cut are retained, and the same recorded states support later requests.
Source: `03-separation.tex:91–112,1211–1287,1335–1392`;
`04-calculus.tex:42–77,223–241,795–817`. -/
theorem WindowTrackedPath.exists_working_seed_withRecording
    (P : PreparedScalarAnswers V.carrier C growth)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {availability : PacketAvailability C plan}
    (a : P.Answer) (record : SelectedHistoryFamily availability 2 (P.working a) → Prop)
    (register : PreparedWindowRecording P near a record)
    {B : ControlledPacketTests F b (P.admission a) ℕ} {O : StripTests n b ℕ}
    (T : WindowTrackedPath V near B O box) (angular : B.InAngularRooms)
    (taylor : Nonempty (OrdinaryTaylorControl B (P.admission a).taylorOrder))
    {p : ℝ} (low : 2 < p) (high : p ≤ V.power)
    (power : ∀ i, (B.test i).geometry.sidePower = p)
    (E : ∀ q, PacketEvaluation C ((P.reading a B).test q))
    (lifts : ∀ i, (E i).lift = V.mark (B.test i).path.freeLog)
    (forward : B.UniformClockFreeThresholds)
    (far : Tendsto (fun q => (B.test q).workingAnchor) atTop atTop)
    (rate : ∀ q (j : Fin m) u, (B.test q).geometry.commonStart < u →
      (B.test q).path.referenceLog j u ≤ 2 * (B.test q).path.rate j u)
    {input : ℕ → PacketTest F n b W} {marks : ℕ → Bool → Fin m → Tag}
    {sign : Bool} {j : Fin m} {z : ℕ → ℂ}
    (calibrated : ∀ q, CertifiedPathWindow (input q) (B.test q))
    (points : ∀ q, CertifiedPointClauses (input q) (marks q) ((P.reading a B).test q) (E q) sign j (z q)) :
    ∃ S : SelectedHistoryFamily availability 2 (P.working a),
      S.family = P.reading a (rateFamily B) ∧ S.Exact ∧ S.bounds.threshold.ClockFree ∧
      record S ∧
      S.GrowthAt (P.working a) growth ∧ S.family.threshold.ClockFree ∧
      WindowTrackedFamily V near growth S.family S.evaluation ∧
      (∀ q, CertifiedPathWindow (input q) (S.family.test q)) ∧
      ∀ q, CertifiedPointClauses (input q) (marks q) (S.family.test q) (S.evaluation q) sign j (z q) := by
  let fit := refines_replyReference (P.working a) (P.reserve_nonnegative a)
  let seed (q : ℕ) := (E q).flag
  obtain ⟨Y, family, held, ownRates, boundRates⟩ :=
    WindowTrackedPath.reply_onAdmissionRates P a T angular taylor low high power seed lifts
  have forwardY : Y.family.UniformClockFreeThresholds := by
    rw [family]
    intro threshold clock names back before
    have longer : (P.working a).backstep ≤ (P.admission a).backstep :=
      le_add_of_nonneg_right (P.reserve_nonnegative a)
    exact forward threshold clock (RateFamily.listed names) back (before.trans (add_le_add longer le_rfl))
  have anchorsY : Tendsto (fun q => (Y.family.test q).workingAnchor) atTop atTop := by
    rw [family]
    exact far
  have rateY (q : ℕ) (l : Fin m) (u : ℝ) (after : (Y.family.test q).geometry.commonStart < u) :
      (Y.family.test q).path.referenceLog l u ≤ 2 * (Y.family.test q).path.rate l u := by
    rw [family] at after ⊢
    exact rate q l u (((B.test q).commonStart_le_weakenCut fit).trans_lt after)
  obtain ⟨controls⟩ := familyControls_of_angular held.angular
  let cohort : PreparedWindowCohort P near a 2 :=
    ⟨Y.family, Y.evaluation, Y.bounds, held, forwardY, fun e he => Or.inl (ownRates e he),
      controls, anchorsY, rateY⟩
  obtain ⟨history, states, recorded⟩ := register cohort
  let S := cohort.select history states
  refine ⟨S, family, cohort.select_exact history states, boundRates, recorded,
    cohort.select_growthAt history states, ownRates, held, fun q => ?_, fun q => ?_⟩
  · change CertifiedPathWindow (input q) (Y.family.test q)
    rw [family]
    exact (calibrated q).on_weaker_request fit
  · have move {U : PacketTest F n b (P.working a)} (eq : U = (P.reading a B).test q)
        (out : PacketEvaluation C U) (mark : out.lift = (E q).lift) :
        CertifiedPointClauses (input q) (marks q) U out sign j (z q) := by
      subst U
      obtain ⟨input, tags, rates, logs, room, error, previous⟩ := points q
      exact ⟨input, mark.trans tags, rates, logs, room, error, previous⟩
    exact move (by rw [family]; rfl) (Y.evaluation q)
      (funext fun sign => funext fun l => Y.lifts q sign l)

set_option maxHeartbeats 4500000 in
/-- The selected admission supplies an exact seed on the literal working
request. The paths, independent inputs and selected marks at points past
its cut are retained, and the same recorded states support later requests.
Source: `03-separation.tex:91–112,1211–1287,1335–1392`;
`04-calculus.tex:42–77,223–241,795–817`. -/
theorem WindowTrackedPath.exists_working_seed_onAvailability
    (P : PreparedScalarAnswers V.carrier C growth)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {availability : PacketAvailability C plan}
    (embed : PreparedHistoryEmbedding P near availability) (a : P.Answer)
    {B : ControlledPacketTests F b (P.admission a) ℕ} {O : StripTests n b ℕ}
    (T : WindowTrackedPath V near B O box) (angular : B.InAngularRooms)
    (taylor : Nonempty (OrdinaryTaylorControl B (P.admission a).taylorOrder))
    {p : ℝ} (low : 2 < p) (high : p ≤ V.power)
    (power : ∀ i, (B.test i).geometry.sidePower = p)
    (E : ∀ q, PacketEvaluation C ((P.reading a B).test q))
    (lifts : ∀ i, (E i).lift = V.mark (B.test i).path.freeLog)
    (forward : B.UniformClockFreeThresholds)
    (far : Tendsto (fun q => (B.test q).workingAnchor) atTop atTop)
    (rate : ∀ q (j : Fin m) u, (B.test q).geometry.commonStart < u →
      (B.test q).path.referenceLog j u ≤ 2 * (B.test q).path.rate j u)
    {input : ℕ → PacketTest F n b W} {marks : ℕ → Bool → Fin m → Tag}
    {sign : Bool} {j : Fin m} {z : ℕ → ℂ}
    (calibrated : ∀ q, CertifiedPathWindow (input q) (B.test q))
    (points : ∀ q, CertifiedPointClauses (input q) (marks q) ((P.reading a B).test q) (E q) sign j (z q)) :
    ∃ S : SelectedHistoryFamily availability 2 (P.working a),
      S.family = P.reading a (rateFamily B) ∧ S.Exact ∧ S.bounds.threshold.ClockFree ∧
      (∀ q, ∃ h : PreparedTrackedState near P, h.answer = a ∧ S.history q = embed.history h) ∧
      S.GrowthAt (P.working a) growth ∧ S.family.threshold.ClockFree ∧
      WindowTrackedFamily V near growth S.family S.evaluation ∧
      (∀ q, CertifiedPathWindow (input q) (S.family.test q)) ∧
      ∀ q, CertifiedPointClauses (input q) (marks q) (S.family.test q) (S.evaluation q) sign j (z q) := by
  exact WindowTrackedPath.exists_working_seed_withRecording P a _ (embed.recording a) T angular taylor low high power
    E lifts forward far rate calibrated points

set_option maxHeartbeats 4500000 in
/-- The selected admission supplies an exact seed on the literal working
request. The paths, independent inputs and selected marks at points past
its cut are retained, and the same recorded states support later requests.
Source: `03-separation.tex:91–112,1211–1287,1335–1392`;
`04-calculus.tex:42–77,223–241,795–817`. -/
theorem WindowTrackedPath.exists_working_seed_atAdmission
    (P : PreparedScalarAnswers V.carrier C growth)
    (first : PacketRequest m n k b → P.Answer) (paid : ∀ R, PaysFiniteRequest R (P.working (first R)))
    (joins : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins)
    (service : RoomService V near) (regime : PacketRegimeWitness C₀)
    (within : ∀ R, (P.working (first R)).ordinary.larger ⊆ near)
    (below : ∀ a, service.Below (P.admission a)) (a : P.Answer)
    {B : ControlledPacketTests F b (P.admission a) ℕ} {O : StripTests n b ℕ}
    (T : WindowTrackedPath V near B O box) (angular : B.InAngularRooms)
    (taylor : Nonempty (OrdinaryTaylorControl B (P.admission a).taylorOrder))
    {p : ℝ} (low : 2 < p) (high : p ≤ V.power)
    (power : ∀ i, (B.test i).geometry.sidePower = p)
    (E : ∀ q, PacketEvaluation C ((P.reading a B).test q))
    (lifts : ∀ i, (E i).lift = V.mark (B.test i).path.freeLog)
    (forward : B.UniformClockFreeThresholds)
    (far : Tendsto (fun q => (B.test q).workingAnchor) atTop atTop)
    (rate : ∀ q (j : Fin m) u, (B.test q).geometry.commonStart < u →
      (B.test q).path.referenceLog j u ≤ 2 * (B.test q).path.rate j u)
    {input : ℕ → PacketTest F n b W} {marks : ℕ → Bool → Fin m → Tag}
    {sign : Bool} {j : Fin m} {z : ℕ → ℂ}
    (calibrated : ∀ q, CertifiedPathWindow (input q) (B.test q))
    (points : ∀ q, CertifiedPointClauses (input q) (marks q) ((P.reading a B).test q) (E q) sign j (z q)) :
    let H := P.windowHistoryStates first paid joins service regime within below
    ∃ S : SelectedHistoryFamily H.availability 2 (P.working a),
      S.family = P.reading a (rateFamily B) ∧ S.Exact ∧ S.bounds.threshold.ClockFree ∧
      (∀ q, (S.history q : PreparedTrackedState near P).answer = a) ∧
      S.GrowthAt (P.working a) growth ∧ S.family.threshold.ClockFree ∧
      WindowTrackedFamily V near growth S.family S.evaluation ∧
      (∀ q, CertifiedPathWindow (input q) (S.family.test q)) ∧
      ∀ q, CertifiedPointClauses (input q) (marks q) (S.family.test q) (S.evaluation q) sign j (z q) := by
  let H := P.windowHistoryStates first paid joins service regime within below
  let embed : PreparedHistoryEmbedding P near H.availability := ⟨id, fun _ => rfl⟩
  obtain ⟨S, family, exactS, bounds, states, growth, clock, tracked, window, point⟩ :=
    WindowTrackedPath.exists_working_seed_onAvailability P embed a T angular taylor low high power
      E lifts forward far rate calibrated points
  refine ⟨S, family, exactS, bounds, fun q => ?_, growth, clock, tracked, window, point⟩
  obtain ⟨h, atAnswer, same⟩ := states q
  exact same.symm ▸ atAnswer

#print axioms WindowTrackedPath.exists_working_seed_withRecording
#print axioms WindowTrackedPath.exists_working_seed_onAvailability
#print axioms WindowTrackedPath.exists_working_seed_atAdmission

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
