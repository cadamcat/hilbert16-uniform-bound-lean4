import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularPreparedControls
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.CertifiedWindowRecut
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.ReservedWindowAnchorStates
import Hilbert16.CleanRoom.Calculus.ReservedWindowReadingRecut
import Hilbert16.CleanRoom.Calculus.ReservedWindowRetainedComparisons
import Hilbert16.CleanRoom.Calculus.ReservedWindowWorkingSeed
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawContextStartRecut
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.RequestRooms.AngularRooms
/-! # The prepared working seed at the certified columns -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.CleanRoom.RateFamily

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀}
  {V : ServedChart C} {near box : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}
  {W : PacketRequest m n k b}

set_option maxHeartbeats 4500000 in
/-- Move the admitted and literal starts two units along their common
free paths before recording the seed. The new start retains the certified
values, marks and preceding-side comparisons at every selected column.
Source: `03-separation.tex:91–112,142–172,1335–1392`;
`04-calculus.tex:42–77,795–817`. -/
theorem WindowTrackedPath.exists_controlled_seed_withRecording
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
    (seed : ∀ q, PacketFlagEvaluation C (B.test q))
    (E : ∀ q, PacketEvaluation C ((P.reading a B).test q))
    (same : ∀ q, (seed q).lift = (E q).lift) (lifts : ∀ q, (E q).lift = V.mark (B.test q).path.freeLog)
    (shape : ∀ e ∈ B.threshold.comparisons, RateGapExpression e.1)
    (forward : ∀ H : RateThreshold m, (∀ e ∈ H.comparisons, RateGapExpression e.1) →
      ∀ᶠ q in atTop, ∀ u, (B.test q).geometry.commonStart + 1 ≤ u → H.Ready (B.test q).path u)
    (far : Tendsto (fun q => (B.test q).workingAnchor) atTop atTop)
    (rate : ∀ q (j : Fin m) u, (B.test q).geometry.commonStart + 2 < u →
      (B.test q).path.referenceLog j u ≤ 2 * (B.test q).path.rate j u)
    {input : ℕ → PacketTest F n b W} {marks : ℕ → Bool → Fin m → Tag}
    {sign : Bool} {j : Fin m} {z : ℕ → ℂ}
    (calibrated : ∀ q, CertifiedPathWindow (input q) (B.test q))
    (points : ∀ q, CertifiedPointClauses (input q) (marks q) ((P.reading a B).test q) (E q) sign j (z q))
    (past : ∀ q, ((P.reading a B).test q).geometry.commonStart + 2 < (z q).re)
    {K : ComplexPathLiftControl} {farControl : RateThreshold m} {side : ℝ} {localRoom : Set (ComplexSpace n)}
    (control : WithinControls B K farControl side) (localFit : box ⊆ localRoom) :
    ∃ S : SelectedHistoryFamily availability 2 (P.working a),
      S.Exact ∧ S.bounds.threshold.ClockFree ∧
      record S ∧
      S.GrowthAt (P.working a) growth ∧ S.family.threshold.ClockFree ∧
      WindowTrackedFamily V near growth S.family S.evaluation ∧
      (∀ q, CertifiedPathWindow (input q) (S.family.test q)) ∧
      (∀ q, CertifiedPointClauses (input q) (marks q) (S.family.test q) (S.evaluation q) sign j (z q)) ∧
      WithinControls S.family K farControl side ∧ WindowTrackedFamily V localRoom growth S.family S.evaluation ∧
      (∀ q, PacketTestStartRestriction ((P.reading a B).test q) (S.family.test q)
        (((P.reading a B).test q).geometry.commonStart + 2) ((B.test q).workingAnchor + 2)) ∧
      ∃ U : ControlledPacketTests F b (P.admission a) ℕ,
        S.family = P.reading a U ∧ U.InAngularRooms ∧ V.carrier.Carries U := by
  let fit := refines_replyReference (P.working a) (P.reserve_nonnegative a)
  let anchor (q : ℕ) := (B.test q).workingAnchor + 2
  have later (q : ℕ) : (B.test q).workingAnchor ≤ anchor q := le_add_of_nonneg_right (by norm_num)
  obtain ⟨cut, flags, cutAngular, cutTaylor, _, kept⟩ :=
    contextTests_reanchor_at_order B angular seed taylor anchor later
  have laterCut (q : ℕ) : (B.test q).workingAnchor - (P.admission a).backstep ≤
      (cut.family.test q).workingAnchor - (P.admission a).backstep := by
    rw [(cut.tests q).anchor]
    exact sub_le_sub_right (later q) _
  have trackCut : WindowTrackedPath V near cut.family O box :=
    T.of_later (fun q => (cut.tests q).path) (fun q => (cut.tests q).ordinary.trans (T.ordinary q)) laterCut
  have newStart (q : ℕ) : (cut.family.test q).geometry.commonStart = (B.test q).geometry.commonStart + 2 := by
    rw [(cut.tests q).start, (B.test q).geometry_backstep]
    dsimp only [anchor]
    ring
  have newPower (q : ℕ) : (cut.family.test q).geometry.sidePower = p := (cut.tests q).sidePower.trans (power q)
  let literalFlag (q : ℕ) := weakenFlag (flags q) fit
  have marked (q : ℕ) : (literalFlag q).lift = V.mark (cut.family.test q).path.freeLog := by
    change (flags q).lift = _
    rw [(kept q).1, (cut.tests q).path]
    exact (same q).trans (lifts q)
  obtain ⟨out, _, _, evalHeld, _⟩ :=
    WindowTrackedPath.exists_evaluation_atAdmission P a trackCut cutAngular cutTaylor low high newPower literalFlag marked
  have outMarks (q : ℕ) : (out q).lift = V.mark (cut.family.test q).path.freeLog :=
    (evalHeld q).trans (marked q)
  have readStart (q : ℕ) :
      anchor q - (P.working a).backstep = ((P.reading a B).test q).geometry.commonStart + 2 := by
    rw [((P.reading a B).test q).geometry_backstep]
    change (B.test q).workingAnchor + 2 - (P.working a).backstep =
      (B.test q).workingAnchor - (P.working a).backstep + 2
    ring
  have readCut (q : ℕ) :
      PacketTestStartRestriction ((P.reading a B).test q) ((P.reading a cut.family).test q)
        (((P.reading a B).test q).geometry.commonStart + 2) (anchor q) := by
    rw [← readStart]
    exact (cut.tests q).on_weaker_request fit (later q)
  have forwardCut : cut.family.UniformClockFreeThresholds := by
    intro H free names extra nonnegative
    have read := forward H (fun e he => by
      obtain ⟨d, there, eq⟩ := names e he
      rw [eq]
      exact shape d (cut.threshold ▸ there))
    obtain ⟨N, ready⟩ := eventually_atTop.mp read
    refine ⟨N, fun q late u past => ?_⟩
    rw [(cut.tests q).path]
    apply ready q late
    have h := newStart q
    rw [(cut.family.test q).geometry_backstep] at h
    linarith
  have farCut : Tendsto (fun q => (cut.family.test q).workingAnchor) atTop atTop :=
    (tendsto_atTop_add_const_right _ 2 far).congr fun q => (cut.tests q).anchor.symm
  have rateCut (q : ℕ) (l : Fin m) (u : ℝ) (past' : (cut.family.test q).geometry.commonStart < u) :
      (cut.family.test q).path.referenceLog l u ≤ 2 * (cut.family.test q).path.rate l u := by
    rw [(cut.tests q).path]
    rw [newStart] at past'
    exact rate q l u past'
  have atColumn (q : ℕ) : CertifiedPathWindow (input q) (cut.family.test q) :=
    (calibrated q).on_restriction (cut.tests q) (laterCut q)
  have atPoint (q : ℕ) :
      CertifiedPointClauses (input q) (marks q) ((P.reading a cut.family).test q) (out q) sign j (z q) :=
    (points q).on_restriction (readCut q)
      ((evalHeld q).trans ((kept q).1.trans (same q))) (past q)
  obtain ⟨S, family, exactS, bounds, answers, grow, clock, tracked, window, point⟩ :=
    WindowTrackedPath.exists_working_seed_withRecording P a record register
      trackCut cutAngular cutTaylor low high newPower out outMarks forwardCut farCut rateCut atColumn atPoint
  have controlled : WithinControls S.family K farControl side := by
    rw [family]
    exact ((control.on_start_restriction cut).rateFamily).weaken fit rfl
  have localCut : WindowTrackedPath V localRoom cut.family O box :=
    ⟨{ trackCut.toWindowTrackedPathRays with inside := localFit }, trackCut.explicit⟩
  have localTracked : WindowTrackedPath V localRoom (P.reading a (rateFamily cut.family)) O box :=
    localCut.of_later (fun _ => rfl) localCut.ordinary
      (fun q => sub_le_sub_left (le_add_of_nonneg_right (P.reserve_nonnegative a)) (cut.family.test q).workingAnchor)
  have localHeld : WindowTrackedFamily V localRoom growth S.family S.evaluation := by
    have local' : WindowTrackedPath V localRoom S.family O box := family.symm ▸ localTracked
    exact ⟨⟨O, box, local'.whole, local'.references, local'.compact, local'.inside, local'.range,
      local'.ordinary, local'.started, local'.slow⟩, local'.explicit, tracked.angular,
      tracked.taylor, tracked.lifts, tracked.power, tracked.labels⟩
  have carried : V.carrier.Carries (rateFamily cut.family) := V.carrier_carries.mpr
    ⟨trackCut.rulesTo, fun i => (newPower i).le.trans high, trackCut.references, cutTaylor⟩
  refine ⟨S, exactS, bounds, answers, grow, clock, tracked, window, point, controlled, localHeld,
    (fun q => ?_), rateFamily cut.family, family, RateFamily.inAngularRooms cutAngular, carried⟩
  rw [family]
  exact readCut q

set_option maxHeartbeats 4500000 in
/-- Move the admitted and literal starts two units along their common
free paths before recording the seed. The new start retains the certified
values, marks and preceding-side comparisons at every selected column.
Source: `03-separation.tex:91–112,142–172,1335–1392`;
`04-calculus.tex:42–77,795–817`. -/
theorem WindowTrackedPath.exists_controlled_seed_withReference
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
    (seed : ∀ q, PacketFlagEvaluation C (B.test q))
    (E : ∀ q, PacketEvaluation C ((P.reading a B).test q))
    (same : ∀ q, (seed q).lift = (E q).lift) (lifts : ∀ q, (E q).lift = V.mark (B.test q).path.freeLog)
    (shape : ∀ e ∈ B.threshold.comparisons, RateGapExpression e.1)
    (forward : ∀ H : RateThreshold m, (∀ e ∈ H.comparisons, RateGapExpression e.1) →
      ∀ᶠ q in atTop, ∀ u, (B.test q).geometry.commonStart + 1 ≤ u → H.Ready (B.test q).path u)
    (far : Tendsto (fun q => (B.test q).workingAnchor) atTop atTop)
    (rate : ∀ q (j : Fin m) u, (B.test q).geometry.commonStart + 2 < u →
      (B.test q).path.referenceLog j u ≤ 2 * (B.test q).path.rate j u)
    {input : ℕ → PacketTest F n b W} {marks : ℕ → Bool → Fin m → Tag}
    {sign : Bool} {j : Fin m} {z : ℕ → ℂ}
    (calibrated : ∀ q, CertifiedPathWindow (input q) (B.test q))
    (points : ∀ q, CertifiedPointClauses (input q) (marks q) ((P.reading a B).test q) (E q) sign j (z q))
    (past : ∀ q, ((P.reading a B).test q).geometry.commonStart + 2 < (z q).re)
    {K : ComplexPathLiftControl} {farControl : RateThreshold m} {side : ℝ} {localRoom : Set (ComplexSpace n)}
    (control : WithinControls B K farControl side) (localFit : box ⊆ localRoom) :
    let H := P.windowHistoryStates first paid joins service regime within below
    ∃ S : SelectedHistoryFamily H.availability 2 (P.working a),
      S.Exact ∧ S.bounds.threshold.ClockFree ∧
      (∀ q, (S.history q : PreparedTrackedState near P).answer = a) ∧
      S.GrowthAt (P.working a) growth ∧ S.family.threshold.ClockFree ∧
      WindowTrackedFamily V near growth S.family S.evaluation ∧
      (∀ q, CertifiedPathWindow (input q) (S.family.test q)) ∧
      (∀ q, CertifiedPointClauses (input q) (marks q) (S.family.test q) (S.evaluation q) sign j (z q)) ∧
      WithinControls S.family K farControl side ∧ WindowTrackedFamily V localRoom growth S.family S.evaluation ∧
      (∀ q, PacketTestStartRestriction ((P.reading a B).test q) (S.family.test q)
        (((P.reading a B).test q).geometry.commonStart + 2) ((B.test q).workingAnchor + 2)) ∧
      ∃ U : ControlledPacketTests F b (P.admission a) ℕ,
        S.family = P.reading a U ∧ U.InAngularRooms ∧ V.carrier.Carries U := by
  let H := P.windowHistoryStates first paid joins service regime within below
  let embed : PreparedHistoryEmbedding P near H.availability := ⟨id, fun _ => rfl⟩
  obtain ⟨S, exactS, bounds, states, growth, clock, tracked, window, point, controlled, localHeld, cut, admitted⟩ :=
    WindowTrackedPath.exists_controlled_seed_withRecording P a _ (embed.recording a) T angular taylor low high power seed E same lifts
      shape forward far rate calibrated points past control localFit
  refine ⟨S, exactS, bounds, fun q => ?_, growth, clock, tracked, window, point, controlled, localHeld, cut, admitted⟩
  obtain ⟨h, answer, sameHistory⟩ := states q
  exact sameHistory.symm ▸ answer

set_option maxHeartbeats 4500000 in
/-- Move the admitted and literal starts two units along their common
free paths before recording the seed. The new start retains the certified
values, marks and preceding-side comparisons at every selected column.
Source: `03-separation.tex:91–112,142–172,1335–1392`;
`04-calculus.tex:42–77,795–817`. -/
theorem WindowTrackedPath.exists_controlled_seed_atAdmission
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
    (seed : ∀ q, PacketFlagEvaluation C (B.test q))
    (E : ∀ q, PacketEvaluation C ((P.reading a B).test q))
    (same : ∀ q, (seed q).lift = (E q).lift) (lifts : ∀ q, (E q).lift = V.mark (B.test q).path.freeLog)
    (shape : ∀ e ∈ B.threshold.comparisons, RateGapExpression e.1)
    (forward : ∀ H : RateThreshold m, (∀ e ∈ H.comparisons, RateGapExpression e.1) →
      ∀ᶠ q in atTop, ∀ u, (B.test q).geometry.commonStart + 1 ≤ u → H.Ready (B.test q).path u)
    (far : Tendsto (fun q => (B.test q).workingAnchor) atTop atTop)
    (rate : ∀ q (j : Fin m) u, (B.test q).geometry.commonStart + 2 < u →
      (B.test q).path.referenceLog j u ≤ 2 * (B.test q).path.rate j u)
    {input : ℕ → PacketTest F n b W} {marks : ℕ → Bool → Fin m → Tag}
    {sign : Bool} {j : Fin m} {z : ℕ → ℂ}
    (calibrated : ∀ q, CertifiedPathWindow (input q) (B.test q))
    (points : ∀ q, CertifiedPointClauses (input q) (marks q) ((P.reading a B).test q) (E q) sign j (z q))
    (past : ∀ q, ((P.reading a B).test q).geometry.commonStart + 2 < (z q).re)
    {K : ComplexPathLiftControl} {farControl : RateThreshold m} {side : ℝ} {localRoom : Set (ComplexSpace n)}
    (control : WithinControls B K farControl side) (localFit : box ⊆ localRoom) :
    let H := P.windowHistoryStates first paid joins service regime within below
    ∃ S : SelectedHistoryFamily H.availability 2 (P.working a),
      S.Exact ∧ S.bounds.threshold.ClockFree ∧
      (∀ q, (S.history q : PreparedTrackedState near P).answer = a) ∧
      S.GrowthAt (P.working a) growth ∧ S.family.threshold.ClockFree ∧
      WindowTrackedFamily V near growth S.family S.evaluation ∧
      (∀ q, CertifiedPathWindow (input q) (S.family.test q)) ∧
      (∀ q, CertifiedPointClauses (input q) (marks q) (S.family.test q) (S.evaluation q) sign j (z q)) ∧
      WithinControls S.family K farControl side ∧ WindowTrackedFamily V localRoom growth S.family S.evaluation ∧
      ∀ q, PacketTestStartRestriction ((P.reading a B).test q) (S.family.test q)
        (((P.reading a B).test q).geometry.commonStart + 2) ((B.test q).workingAnchor + 2) := by
  obtain ⟨S, exactS, bounds, answers, grows, clock, tracked, window, point, controlled, localHeld, cut, _⟩ :=
    WindowTrackedPath.exists_controlled_seed_withReference P first paid joins service regime within below a
      T angular taylor low high power seed E same lifts shape forward far rate calibrated points past control localFit
  exact ⟨S, exactS, bounds, answers, grows, clock, tracked, window, point, controlled, localHeld, cut⟩

#print axioms WindowTrackedPath.exists_controlled_seed_withRecording
#print axioms WindowTrackedPath.exists_controlled_seed_withReference
#print axioms WindowTrackedPath.exists_controlled_seed_atAdmission

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
