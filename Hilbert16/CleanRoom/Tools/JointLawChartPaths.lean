import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AimedFamily
import Hilbert16.CleanRoom.Calculus.AimedProfiles
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.TrackedTests
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.TargetNormalization
import Hilbert16.CleanRoom.Tools.JointLawChartHistories
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.OrdinaryPacketPackages.RequestRooms
import Hilbert16.PacketCalculus.ValueOffsetProfiles
import Hilbert16.PositivePackets.Pending.FixedOrdinaryRegimeTargets
/-! # The forward families of a served chart

The availability of the scalar of the frame has the tracked states as its histories. A selected family is certified when it
is a tracked family with the estimates of an answer. The families through the targets of a planned request, the families
aimed at a receding lead after their anchors and the ordinary probes are certified. Their logarithms are at most twice
their speeds.
Source: `02-flags.tex:288–407,429–487,581–697`; `03-separation.tex:78–112,142–172,1107–1166,1211–1299,1335–1392`;
`04-calculus.tex:34–77,95–158,223–241,288–304,663–694,704–794`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.OneRateLayers.PathSupply Hilbert16.FramePolynomial Hilbert16.PacketCalculus
open Hilbert16.EliminationCharts
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}

/-- A target sequence along strictly increasing indices is a target sequence of every request whose smaller room
contains the first one's. Source: `03-separation.tex:228–235,1288–1299`. -/
theorem _root_.Hilbert16.Blueprint.PacketTargets.along {R₁ R₂ : PacketRequest m n k b} (T : PacketTargets C R₁)
    (room : R₁.ordinary.smaller ⊆ R₂.ordinary.smaller) (σ : ℕ → ℕ) (strict : StrictMono σ) :
    ∃ T' : PacketTargets C R₂, (∀ q, T'.point q = T.point (σ q)) ∧ ∀ q, T'.lift q = T.lift (σ q) :=
  ⟨{  firstBand := T.firstBand
      firstBand_zero := T.firstBand_zero
      point := fun q => T.point (σ q)
      point_admissible := fun q => T.point_admissible (σ q)
      lift := fun q => T.lift (σ q)
      lift_real := fun q => T.lift_real (σ q)
      central := fun q => T.central (σ q)
      logarithm := fun q i => T.logarithm (σ q) i
      background := fun q i => T.background (σ q) i
      logarithm_real := fun q i => T.logarithm_real (σ q) i
      background_real := fun q i => T.background_real (σ q) i
      ordinary_range := fun q => room (T.ordinary_range (σ q))
      flag := T.flag.reindex σ strict
      flag_saturated := T.flag_saturated.reindex σ strict
      flag_scale := fun q i => T.flag_scale (σ q) i
      flag_background := fun q i => T.flag_background (σ q) i },
    fun _ => rfl, fun _ => rfl⟩

namespace OwnAnswers

/-- The first answers have their ordinary rooms in the neighbourhood of the service, and every answer lies below the
ceilings of the service: its orders are at most a bound and its angles below the ceiling of the bound.
Source: `03-separation.tex:91–98`; `04-calculus.tex:128–134,494–537`. -/
def FirstRoomsIn (P : OwnAnswers V growth) (S : RoomService V near) : Prop :=
  (∀ R, (P.answers.working (P.first R)).ordinary.larger ⊆ near) ∧ ∀ a, S.Below (P.answers.working a)

/-- The tracked states of the scalar of the frame with their continuations and the families through targets.
Source: `03-separation.tex:78–112,142–172,1107–1115,1211–1287,1335–1392`; `04-calculus.tex:34–77,95–158,223–241`. -/
def trackedStates (P : OwnAnswers V growth) (S : RoomService V near) (regime : PacketRegimeWitness C₀)
    (within : P.FirstRoomsIn S) : PolynomialHistoryStates P.plan growth where
  History := TrackedState near P.answers
  state := TrackedState.state
  planned_joins := P.joins
  next := fun h R later _ => by
    obtain ⟨reached, base, collars, window⟩ := h.continues S regime within.2 R later
    exact ⟨reached, base, fun sign j here next z hz _ => collars sign j here next hz, window⟩
  through := fun R T => by
    obtain ⟨σ, strict, ⟨X⟩⟩ := exists_testsAtTargets S regime (within.1 R) (within.2 _) T
    obtain ⟨I, bounds, -, -, held⟩ := exists_anchorFamily P.answers (P.first R) T strict X
    exact ⟨I, bounds, fun q => TrackedState.ofMember (P.first R) bounds held.members q, fun q => rfl⟩
  state_growth := fun h L fit => h.held.labels L fit

/-- The histories of the frame at its answers. Source: `02-flags.tex:288–336`; `03-separation.tex:78–112,1107–1115,1335–1374`;
`04-calculus.tex:34–77,223–241`. -/
def trackedHistories (P : OwnAnswers V growth) (S : RoomService V near) (regime : PacketRegimeWitness C₀)
    (within : P.FirstRoomsIn S) : P.Histories where
  supply := (P.trackedStates S regime within).availability
  labels := (P.trackedStates S regime within).availability_growth
  carried := fun h => by
    obtain ⟨O, box, tracked⟩ := h.held.strips
    obtain ⟨p, -, high, power⟩ := h.held.power
    exact ⟨h.held.rules (), (power ()).trans_le high, tracked.references ()⟩
  rate := 2
  rate_positive := two_pos
  certified := fun R S => ∃ (a : P.answers.Answer) (_ : P.answers.working a = R),
    TrackedFamily V near growth S.family S.evaluation
  certified_background := by
    rintro _ _ ⟨a, rfl, _⟩
    exact P.answers.background a
  certified_background_later := by
    rintro _ _ ⟨a, rfl, _⟩ Q later _ fit
    exact P.answers.later_background a later fit
  certified_growth := fun R S held L ext => by
    obtain ⟨_, _, tracked⟩ := held
    exact tracked.labels L ext.refines

variable {P : OwnAnswers V growth} {S : RoomService V near} {regime : PacketRegimeWitness C₀} {within : P.FirstRoomsIn S}

/-- A tracked family with the estimates of an answer, as a selected family of the histories.
Source: `03-separation.tex:78–112,1211–1287,1335–1374`; `04-calculus.tex:34–77`. -/
def selectTracked (S : RoomService V near) (regime : PacketRegimeWitness C₀) (within : P.FirstRoomsIn S)
    (a : P.answers.Answer) {A : ControlledPacketTests F b (P.answers.working a) ℕ} {E : ∀ q, PacketEvaluation C (A.test q)}
    (bounds : DifferentiatedPacketBounds A E) (held : TrackedFamily V near growth A E)
    (forward : A.UniformClockFreeThresholds)
    (split : ∀ e ∈ A.threshold.comparisons, e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor)
    (controls : UniformFamilyControls A) (far : Tendsto (fun q => (A.test q).workingAnchor) atTop atTop)
    (rate : ∀ q (i : Fin m) (u : ℝ), (A.test q).geometry.commonStart < u →
      (A.test q).path.referenceLog i u ≤ 2 * (A.test q).path.rate i u) :
    SelectedHistoryFamily (P.trackedHistories S regime within).supply (P.trackedHistories S regime within).rate
      (P.answers.working a) where
  family := A
  evaluation := E
  bounds := bounds
  history := fun q => (TrackedState.ofMember a bounds held.members q : TrackedState near P.answers)
  request := fun _ => rfl
  tests := fun _ => HEq.rfl
  lifts := fun _ => rfl
  forward := forward
  clock_split := split
  controls := controls
  anchors_far := far
  rate := rate

theorem selectTracked_growth (a : P.answers.Answer) {A : ControlledPacketTests F b (P.answers.working a) ℕ}
    {E : ∀ q, PacketEvaluation C (A.test q)} (bounds : DifferentiatedPacketBounds A E)
    (held : TrackedFamily V near growth A E) (forward : A.UniformClockFreeThresholds)
    (split : ∀ e ∈ A.threshold.comparisons, e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor)
    (controls : UniformFamilyControls A) (far : Tendsto (fun q => (A.test q).workingAnchor) atTop atTop)
    (rate : ∀ q (i : Fin m) (u : ℝ), (A.test q).geometry.commonStart < u →
      (A.test q).path.referenceLog i u ≤ 2 * (A.test q).path.rate i u) {R : PacketRequest m n k b}
    (refines : R.Refines (P.answers.working a)) :
    (selectTracked S regime within a bounds held forward split controls far rate).GrowthAt R growth := fun L ext =>
  ⟨held.labels L (ext.refines.trans refines), fun q => (held.reindex fun _ : Unit => q).labels L (ext.refines.trans refines)⟩

/-- The families through given targets, at their anchors.
Source: `02-flags.tex:288–407`; `03-separation.tex:78–112,1211–1287,1335–1392`; `04-calculus.tex:34–77,704–794`. -/
theorem trackedHistories_targets : (P.trackedHistories S regime within).TargetFamilies := by
  intro d M R T inside
  obtain ⟨σ, strict, ⟨X⟩⟩ := exists_testsAtTargets S regime (within.1 R) (within.2 _) T
  obtain ⟨I, bounds, family, index, held⟩ := exists_anchorFamily P.answers (P.first R) T strict X
  obtain ⟨controls⟩ := X.controls
  have test (q : ℕ) : I.family.test q = X.family.test q := by rw [family]
  refine ⟨I, X.anchorProfile I family (fun q i => by rw [index]), fun q z => ?_, ⟨bounds⟩, ⟨{
      start := controls.start
      path_bound := fun q => by rw [test q]; exact controls.path_bound q
      polylogPower := controls.polylogPower
      polylog_bound := fun q => by rw [test q]; exact controls.polylog_bound q
      bufferPower := controls.bufferPower
      buffer_bound := fun q => by rw [test q]; exact controls.buffer_bound q
      sideWeight := controls.sideWeight
      side_weight_bound := fun q => by rw [test q]; exact controls.side_weight_bound q
      epsilon := controls.epsilon
      epsilon_positive := controls.epsilon_positive
      epsilon_fixed := fun q j => by rw [test q]; exact controls.epsilon_fixed q j }⟩, family ▸ X.forward,
    fun q j u past => ?_, fun L ext => held.labels L (ext.refines.trans (P.plan R).refines),
    fun q => (TrackedState.ofMember (P.first R) bounds held.members q : TrackedState near P.answers), fun q => ⟨rfl, HEq.rfl, rfl,
      fun L ext => (held.reindex fun _ : Unit => q).labels L (ext.refines.trans (P.plan R).refines)⟩⟩
  · rw [test q, X.value]
    exact X.plane d M q (inside _) z
  · rw [test q] at past ⊢
    exact X.speed q j u past

/-- The anchor families through given targets are carried by the chart: tuned and tracked, at the side power of the
chart, with the Taylor controls of the request. Source: `03-separation.tex:78–112,1335–1392`; `04-calculus.tex:46–77`. -/
theorem trackedHistories_carriedTargets : (P.trackedHistories S regime within).CarriedTargets := by
  intro R T
  obtain ⟨σ, strict, ⟨X⟩⟩ := exists_testsAtTargets S regime (within.1 R) (within.2 _) T
  obtain ⟨I, bounds, family, -, held⟩ := exists_anchorFamily P.answers (P.first R) T strict X
  refine ⟨I, V.carrier_carries.mpr ?_,
    fun q => (TrackedState.ofMember (P.first R) bounds held.members q : TrackedState near P.answers),
    fun q => ⟨rfl, HEq.rfl, rfl⟩⟩
  rw [family]
  exact ⟨X.tracked.rulesTo, fun q => (X.side_power q).le, X.tracked.references, X.taylor⟩

/-- The families aimed at given targets, at a receding lead after their anchors.
Source: `02-flags.tex:288–336,429–487`; `03-separation.tex:78–112,1131–1166,1288–1299,1335–1374`;
`04-calculus.tex:288–304,704–790`. -/
theorem trackedHistories_aimed : CertifiedAimedGrowthClause (P.trackedHistories S regime within).supply
    (P.trackedHistories S regime within).rate growth (P.trackedHistories S regime within).certified := by
  intro d M R T inside
  obtain ⟨σ, lead, strict, nonneg, recede, ⟨X⟩⟩ := exists_testsBeforeTargets S regime (within.1 R) (within.2 _) T
  obtain ⟨E, bounds, held, lifts, -⟩ := X.exists_evaluation P.answers (P.first R)
  obtain ⟨controls⟩ := X.controls
  have times : (fun q => (X.family.test q).workingAnchor + lead q) = X.time := funext fun q => by
    rw [X.working q]
    rfl
  let Z := selectTracked S regime within (P.first R) bounds held X.forward.clockFree (fun e used => Or.inl (X.clock_free e used))
    controls (X.recede.congr fun q => (X.working q).symm) X.speed
  refine ⟨σ, lead, Z, strict, nonneg, recede, fun q => (X.working q).symm, fun q => ?_, fun q => ?_, fun back _ => ?_,
    fun q z => ?_, ⟨P.first R, rfl, held⟩, selectTracked_growth _ _ _ _ _ _ _ _ (P.plan R).refines, ?_⟩
  · have h := X.input (fun q l => T.flag.positive _ _) q
    rw [← congrFun times q, T.point_eq] at h
    exact h
  · exact (congrFun (congrFun (lifts q) true) C.firstBand).trans (X.target_lift q true _ C.firstBand_zero)
  · obtain ⟨slope, small, bound⟩ := X.slowStrips nonneg
    exact ⟨1, slope, one_pos, small, fun q z _ thin => bound q z thin⟩
  · change OrdinaryConstraint b M ((X.family.test q).ordinary.value z)
    rw [X.value]
    exact X.plane d M q (inside _) z
  · have h := X.slowProfile nonneg
    rw [← times] at h
    exact slowValueOffsetProfile_of_tests (fun _ => rfl) h

set_option maxHeartbeats 1000000 in
/-- The ordinary probes along every regime sequence of the frame, in every neighbourhood of the ordinary point.
Source: `02-flags.tex:288–336,429–487`; `03-separation.tex:91–98,1131–1166,1288–1299,1335–1374`;
`04-calculus.tex:46–77,288–304,704–790`. -/
theorem trackedHistories_probes {K : Set (ComplexSpace n)} (nbhd : K ∈ 𝓝 (fun j => (b j : ℂ))) :
    CertifiedRequestProbeGrowthClause (P.trackedHistories S regime within).supply (P.trackedHistories S regime within).rate
      growth (P.trackedHistories S regime within).certified K := by
  intro A d M R₀ joins
  obtain ⟨r, positive, ball⟩ := Metric.mem_nhds_iff.mp nbhd
  let O := Hilbert16.OrdinaryPacketPackages.ballRoom R₀.ordinary (r / 2) (half_pos positive)
  let R₁ := R₀.withRoom O
  let W := P.answers.working (P.first R₁)
  have paid : R₁.Refines W := (P.plan R₁).refines
  have grows : R₀.GrowthExtension R₁ := {
    refines := ⟨Subset.rfl, Subset.rfl, Subset.rfl, fun _ h => h, le_rfl, fun _ => le_rfl, fun _ h => h, Subset.rfl, le_rfl,
      le_rfl, le_rfl, inter_subset_left, inter_subset_left, fun _ h => h⟩
    retainedJoins := rfl
    derivatives := Subset.rfl
    maximumJoinEpsilon := rfl
    normalizations := rfl
    jetOrder := rfl
    taylorOrder := rfl
    backstep := rfl
    angularBufferPowers := rfl
    safeIntervalLength := rfl
    collarWindowConstant := rfl }
  have continuous : Continuous (fun t : Space n => fun j => (t j : ℂ)) :=
    continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  refine ⟨{t | (fun j => (t j : ℂ)) ∈ W.ordinary.smaller}, W.ordinary.smaller_open.preimage continuous,
    W.ordinary.contains_germ, fun t here held => ?_⟩
  obtain ⟨s, strictS, Q, points⟩ := Hilbert16.PositivePackets.exists_fixed_ordinary_regime_targets C A
    (Target.independent C) (Target.dependent C) W t
    (P.answers.ordinary _ t (W.ordinary.closure_inside (subset_closure here))) here
  obtain ⟨σ, lead, strict, nonneg, recede, ⟨X₀⟩⟩ := exists_testsBeforeTargets S regime (within.1 R₁) (within.2 _) Q
  have ordinary : (fun q j => Q.point (σ q) (Fin.castAdd k j)) = fun _ => t := by
    funext q j
    rw [points, Fin.append_left]
  obtain ⟨X, lift, input⟩ : ∃ X : AimedTests V near W (fun _ => t) (fun q l => Q.flag.scale (σ q) (F.freeNode l)) lead,
      (∀ q, (X.seed q).lift true C.firstBand = Q.lift (σ q)) ∧
      ∀ q, (X.family.test q).input ((X.time q : ℝ) : ℂ) = fun j => (Q.point (σ q) j : ℂ) := by
    rw [← ordinary]
    refine ⟨X₀, fun q => X₀.target_lift q true _ C.firstBand_zero, fun q => ?_⟩
    have h := X₀.input (fun q l => Q.flag.positive _ _) q
    rwa [Q.point_eq] at h
  obtain ⟨Q', points', lifts'⟩ := Q.along (R₂ := W) Subset.rfl σ strict
  obtain ⟨E, bounds, tracked, lifts, -⟩ := X.exists_evaluation P.answers (P.first R₁)
  obtain ⟨controls⟩ := X.controls
  have times : (fun q => (X.family.test q).workingAnchor + lead q) = X.time := funext fun q => by
    rw [X.working q]
    rfl
  let Z := selectTracked S regime within (P.first R₁) bounds tracked X.forward.clockFree
    (fun e used => Or.inl (X.clock_free e used)) controls (X.recede.congr fun q => (X.working q).symm) X.speed
  refine ⟨R₁, W, Z, Q', lead, grows, paid, (P.joins R₁).trans joins, fun z hz => ball ?_, here, nonneg, recede,
    fun q => (X.working q).symm, fun q j => ?_, fun q => ?_, fun q => ?_, fun r ε radius small => ?_, fun q z => ?_,
    ⟨P.first R₁, rfl, tracked⟩, selectTracked_growth _ _ _ _ _ _ _ _ paid, ?_, fun q => s (σ q),
    fun a c h => strictS (strict h), fun q => ?_⟩
  · have h := (paid.2.2.2.2.2.2.2.2.2.2.2.2.1 hz).2
    rwa [show 2 * (r / 2) = r by ring] at h
  · rw [points', points, Fin.append_left]
  · have h := input q
    rw [← congrFun times q] at h
    exact h.trans (funext fun j => by rw [points'])
  · exact (congrFun (congrFun (lifts q) true) C.firstBand).trans ((lift q).trans (lifts' q).symm)
  · have h := X.approaches nonneg radius small
    rw [← times] at h
    exact h
  · change OrdinaryConstraint b M ((X.family.test q).ordinary.value z)
    rw [X.value]
    exact X.plane d M q held z
  · have h := (X.slowProfile nonneg).toTestsValueOffsetProfile
    rw [← times] at h
    exact valueOffsetProfile_of_tests (fun _ => rfl) h
  · funext j
    rw [points', points, Fin.append_right]
    rfl

/-- The probes and the aimed families of the histories. -/
theorem trackedHistories_probesAndAims : (P.trackedHistories S regime within).ProbesAndAims :=
  ⟨fun _ _ nbhd => trackedHistories_probes nbhd, trackedHistories_aimed⟩

#print axioms PacketTargets.along
#print axioms trackedHistories
#print axioms trackedHistories_targets
#print axioms trackedHistories_aimed
#print axioms trackedHistories_probesAndAims

end OwnAnswers

end Hilbert16.CleanRoom.JointGrowth
