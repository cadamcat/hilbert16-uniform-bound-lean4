import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.TrackedLater
import Hilbert16.CleanRoom.Calculus.TrackedTests
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartHistories
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawContextStartRecut
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawLaterBands
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawReplyHorizontalPhase
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.RequestRooms.AngularRooms
/-! # The later families of a served chart

A later finite request first takes its later answer. The tests of a certified family continue on their own paths at this
answer, inside their old rooms, after one common delay. They are then restarted at every larger common shift of the working
anchors, and the answer gives the estimates. The comparisons of the old family are kept and the clock of the anchors is
listed. The certified families can also be restarted at any later working anchors at their own request.
Source: `02-flags.tex:288–364,581–634`; `03-separation.tex:91–112,142–172,187–205,1211–1287,1335–1392`;
`04-calculus.tex:34–77,95–158,223–241,288–304`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.OneRateLayers.PathSupply Hilbert16.FramePolynomial
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {R W : PacketRequest m n k b} {ι : Type} {growth : PacketRequest m n k b → ℝ}

/-! ### More comparisons and later starts -/

/-- A controlled family with more diverging comparisons in its threshold. Source: `03-separation.tex:91–112,1380–1392`. -/
def withComparisons (A : ControlledPacketTests F b R ι) (H : RateThreshold m)
    (diverge : ∀ i e, e ∈ H.comparisons → Tendsto (e.1.eval (A.test i).path) atTop atTop) :
    ControlledPacketTests F b R ι :=
  { A with
    threshold := ⟨H.comparisons ++ A.threshold.comparisons⟩
    logarithm_comparisons := fun j =>
      let ⟨e, used, same⟩ := A.logarithm_comparisons j
      ⟨e, List.mem_append_right _ used, same⟩
    speed_comparisons := fun j =>
      let ⟨e, used, same⟩ := A.speed_comparisons j
      ⟨e, List.mem_append_right _ used, same⟩
    gap_comparisons := fun i j order =>
      let ⟨e, used, same⟩ := A.gap_comparisons i j order
      ⟨e, List.mem_append_right _ used, same⟩
    speed_gap_comparisons := fun i j order =>
      let ⟨e, used, same⟩ := A.speed_gap_comparisons i j order
      ⟨e, List.mem_append_right _ used, same⟩
    comparisons_diverge := fun i e used => (List.mem_append.mp used).elim (diverge i e) (A.comparisons_diverge i e)
    ordinary_room_growth := by
      obtain ⟨K, bound⟩ := A.ordinary_room_growth
      exact ⟨K, fun i sign j z here late ready => bound i sign j z here late
        fun e used => ready e (List.mem_append_right _ used)⟩ }

/-- Tracked tests restart at any later working anchors of their request, with more comparisons in the threshold.
Source: `03-separation.tex:91–112,1211–1287,1335–1392`; `04-calculus.tex:34–77`. -/
theorem Tracked.exists_restarted {A : ControlledPacketTests F b R ℕ} {O : StripTests n b ℕ} {box : Set (ComplexSpace n)}
    (T : Tracked V near A O box) (angular : A.InAngularRooms) (taylor : Nonempty (OrdinaryTaylorControl A R.taylorOrder))
    (E : ∀ i, PacketFlagEvaluation C (A.test i)) (anchor : ℕ → ℝ) (later : ∀ i, (A.test i).workingAnchor ≤ anchor i)
    (H : RateThreshold m) (diverge : ∀ i e, e ∈ H.comparisons → Tendsto (e.1.eval (A.test i).path) atTop atTop) :
    ∃ (B : ControlledPacketTests F b R ℕ) (seed : ∀ i, PacketFlagEvaluation C (B.test i)),
      Tracked V near B O box ∧ B.InAngularRooms ∧ Nonempty (OrdinaryTaylorControl B R.taylorOrder) ∧
        B.threshold = ⟨H.comparisons ++ A.threshold.comparisons⟩ ∧ (UniformHorizontalPhase A → UniformHorizontalPhase B) ∧
        ∀ i, (seed i).lift = (E i).lift ∧
          PacketTestStartRestriction (A.test i) (B.test i) (anchor i - R.backstep) (anchor i) := by
  obtain ⟨D, seed, inside, control, read, same⟩ := contextTests_reanchor_at_order A angular E taylor anchor later
  have moved : Tracked V near D.family O box := T.of_later (fun i => (D.tests i).path)
    (fun i => (D.tests i).ordinary.trans (T.ordinary i)) fun i => by
      rw [(D.tests i).anchor]
      exact sub_le_sub_right (later i) _
  refine ⟨withComparisons D.family H fun i e used => by rw [(D.tests i).path]; exact diverge i e used, seed,
    ⟨⟨moved.whole, moved.references, moved.compact, moved.inside, moved.range, moved.slow, moved.ordinary, moved.started⟩,
      moved.explicit⟩, inside, control, ?_, fun phase => ?_, fun i => ⟨(same i).1, D.tests i⟩⟩
  · change (⟨H.comparisons ++ D.family.threshold.comparisons⟩ : RateThreshold m) = _
    rw [read.threshold]
  · exact uniformHorizontalPhase_of_restriction (A := A) phase read.domains (fun i => by
      change (D.family.test i).path.referenceLog = _
      rw [(D.tests i).path]) read.logarithm

/-- The common angular controls of a family in angular rooms. Source: `03-separation.tex:91–112,1335–1374`. -/
theorem familyControls_of_angular {A : ControlledPacketTests F b R ℕ} (angular : A.InAngularRooms) :
    Nonempty (UniformFamilyControls A) := by
  obtain ⟨P, _, rooms⟩ := angular
  exact ⟨{
    start := 0
    start_bound := fun q => (A.test q).geometry_backstep.le.trans ((le_max_right _ _).trans (le_max_left _ _))
    path_bound := fun q => (A.test q).path_backstep.trans (le_max_left _ _)
    polylogPower := A.polylogBound
    polylog_bound := A.polylog_bound
    bufferPower := A.bufferBound
    buffer_bound := A.buffer_bound
    sideWeight := P.side
    side_weight_bound := fun q => (rooms q).2.1.le
    epsilon := P.epsilon
    epsilon_positive := fun j => (rooms 0).1 j ▸ (A.test 0).geometry.epsilon_positive j
    epsilon_fixed := fun q j => (rooms q).1 j }⟩

/-! ### The later families -/

namespace OwnAnswers

variable {P : OwnAnswers V growth} {S : RoomService V near} {regime : PacketRegimeWitness C₀} {within : P.FirstRoomsIn S}

private theorem clock_diverges (Q : FreePath F) : Tendsto ((RateExpression.sinceAnchor : RateExpression m).eval Q) atTop atTop :=
  tendsto_atTop_add_const_right _ (-Q.anchor) tendsto_id

set_option maxHeartbeats 2000000 in
/-- The later families of the certified families, inside their old rooms, for all large common shifts.
Source: `02-flags.tex:288–364,581–634`; `03-separation.tex:91–112,142–172,187–205,1211–1287,1335–1392`;
`04-calculus.tex:34–77,95–158,223–241,288–304`. -/
theorem trackedHistories_later : (P.trackedHistories S regime within).LaterFamilies := by
  rintro _ old ⟨a, rfl, held⟩ R' later _ range fit _
  let R := P.answers.working a
  let Q := withPhase R' (R.backstep + 1)
  obtain ⟨a', paid, extension, joins, fits⟩ := P.answers.later a Q (withPhase_later _ later)
  obtain ⟨large, fitted⟩ := fits (withPhase_fits _ fit)
  let W := P.answers.working a'
  obtain ⟨bound, jetW, taylorW, belowW⟩ := within.2 a'
  have refines : R'.Refines W := (withPhase_refines R' _).trans paid.refines
  have word : [] ∈ W.derivatives := paid.refines.2.2.1 (Finset.mem_insert_self _ _)
  have shorter : R.backstep < W.backstep :=
    (lt_add_one _).trans_le ((le_max_right _ _).trans paid.refines.2.2.2.2.2.2.2.2.2.2.1)
  obtain ⟨O, box, T⟩ := held.strips
  obtain ⟨p, low, high, power⟩ := held.power
  obtain ⟨p', delay, B, seed, low', below, L, -⟩ := T.later (W := W) S regime old.forward held.angular
    (fun i => (old.evaluation i).flag) held.lifts low high (fun i => (power i).ge) (joins := R.retainedJoins) shorter
    (fun i j here => ((old.family.test i).join_epsilon_guard j).trans (extension.2.1 j here))
    bound jetW taylorW belowW P.answers a' word
    (ControlFit.of_refines W.refines_refl) Subset.rfl (enter := 0) (fun i sign j z here _ => by
      have h := range i sign j z here
      rw [T.ordinary i, O.test_value] at h
      exact large h) 0
  refine ⟨W, refines, extension, fitted, joins, paid.collar, max delay (max 0 (W.backstep - R.backstep)),
    (le_max_left _ _).trans (le_max_right _ _), ?_, fun shift far => ?_⟩
  · linarith [le_max_right delay (max 0 (W.backstep - R.backstep)), le_max_right 0 (W.backstep - R.backstep)]
  have delayed : delay ≤ shift := (le_max_left _ _).trans far
  have paidBack : W.backstep - R.backstep ≤ shift := ((le_max_right _ _).trans (le_max_right _ _)).trans far
  let anchor (i : ℕ) : ℝ := (old.family.test i).workingAnchor + shift
  let H : RateThreshold m := ⟨(RateExpression.sinceAnchor, 0) :: old.family.threshold.comparisons⟩
  obtain ⟨A, flags, TA, angularA, taylorA, threshold, phase, cut⟩ := L.tracked.exists_restarted L.angular L.taylor seed anchor
    (fun i => (L.tests.anchors i).trans (add_le_add_right delayed _)) H (fun i e used => by
      rcases List.mem_cons.mp used with rfl | kept
      · exact clock_diverges _
      · rw [L.path i]
        exact old.family.comparisons_diverge i e kept)
  have path (i : ℕ) : (A.test i).path = (old.family.test i).path := (cut i).2.path.trans (L.path i)
  have lifts (i : ℕ) : (flags i).lift = (old.evaluation i).lift := (cut i).1.trans (L.tests.lifts i)
  have startB (i : ℕ) : (B.test i).geometry.commonStart ≤ (A.test i).geometry.commonStart := by
    rw [(cut i).2.start, (B.test i).geometry_backstep]
    exact sub_le_sub_right ((L.tests.anchors i).trans (add_le_add_right delayed _)) _
  have startOld (i : ℕ) : (old.family.test i).geometry.commonStart ≤ (A.test i).geometry.commonStart := by
    rw [(cut i).2.start, (old.family.test i).geometry_backstep]
    dsimp only [anchor]
    linarith
  obtain ⟨E, bounds, tracked, own, -⟩ := TA.exists_evaluation P.answers a' angularA taylorA low' (below.le.trans high)
    (fun i => (congrArg id (cut i).2.sidePower).trans (L.side_power i)) flags (fun i => by
      rw [lifts i, path i]
      exact held.lifts i)
  obtain ⟨controls⟩ := familyControls_of_angular angularA
  have named : ∀ e ∈ A.threshold.comparisons, e.1 = RateExpression.sinceAnchor ∨
      ∃ t ∈ old.family.threshold.comparisons, e.1 = t.1 := by
    intro e used
    rw [threshold] at used
    rcases List.mem_append.mp used with mine | rate
    · rcases List.mem_cons.mp mine with rfl | kept
      · exact Or.inl rfl
      · exact Or.inr ⟨e, kept, rfl⟩
    · have one : CommonFar old.family ⟨[e]⟩ := fun d here => by
        rw [List.mem_singleton.mp here]
        exact L.rates e rate
      exact Or.inr (one.expressions e (List.mem_singleton.mpr rfl))
  have forward : A.UniformClockFreeThresholds := by
    intro G clockFree names s below
    obtain ⟨N, ready⟩ := old.forward G clockFree (fun e used => by
      obtain ⟨t, member, same⟩ := names e used
      rcases named t member with clock | ⟨d, kept, equal⟩
      · have free := clockFree e used
        rw [same, clock] at free
        exact free.elim
      · exact ⟨d, kept, same.trans equal⟩) (R.backstep + 1) le_rfl
    refine ⟨N, fun q late u past => ?_⟩
    rw [path q]
    refine ready q late u ?_
    rw [(cut q).2.anchor] at past
    dsimp only [anchor] at past
    linarith
  let Z := selectTracked S regime within a' bounds tracked forward (fun e used => by
      rcases named e used with clock | ⟨t, member, same⟩
      · exact Or.inr clock
      · rw [same]
        exact old.clock_split t member) controls
    ((tendsto_atTop_add_const_right _ shift old.anchors_far).congr fun q => (cut q).2.anchor.symm)
    (fun q j u past => by
      rw [path q]
      exact old.rate q j u ((startOld q).trans_lt past))
  refine ⟨Z, fun q => ⟨bounds.reindex fun _ => q, rfl⟩, Eventually.of_forall fun q => ?_, fun q => ⟨?_, (cut q).2.anchor, ?_,
    fun sign j here => ⟨?_, fun u past _ => ?_, fun z here' _ => ?_⟩⟩, fun e used => ?_, ?_, phase L.phase, ⟨a', rfl, tracked⟩,
    selectTracked_growth _ _ _ _ _ _ _ _ refines, fun _ q sign j z here => ?_⟩
  · change (A.test q).workingAnchor - W.backstep - 2 ≤ (A.test q).geometry.commonStart
    rw [(A.test q).geometry_backstep]
    linarith
  · obtain ⟨s1, s2, s3, s4, s5, s6⟩ := L.tests.path q
    change SamePacketPath (old.family.test q) (A.test q)
    unfold SamePacketPath
    rw [(cut q).2.path, (cut q).2.ordinary]
    exact ⟨s1, s2, s3, s4, s5, s6⟩
  · exact (own q).trans (lifts q)
  · change (A.test q).geometry.epsilon j = _
    rw [(cut q).2.epsilon]
    exact L.tests.angles q j here
  · change ((A.test q).geometry.room sign j).start < u at past
    change ((A.test q).geometry.room sign j).good u = _
    rw [((cut q).2.rooms sign j).2.1]
    exact L.tests.contours q sign j here u
      ((startB q).trans_lt (((A.test q).geometry.common_start sign j).symm.trans_lt past))
  · change z ∈ ((A.test q).geometry.room sign j).collar at here'
    rw [(cut q).2.collars sign j] at here'
    exact L.collars q sign j here here'.1
  · refine ⟨e, ?_, rfl⟩
    change e ∈ A.threshold.comparisons
    rw [threshold]
    exact List.mem_append_left _ (List.mem_cons_of_mem _ used)
  · refine ⟨(RateExpression.sinceAnchor, 0), ?_, rfl⟩
    change _ ∈ A.threshold.comparisons
    rw [threshold]
    exact List.mem_append_left _ List.mem_cons_self
  · change z ∈ ((A.test q).geometry.room sign j).domain at here
    rw [(cut q).2.domains sign j] at here
    exact L.rooms q sign j here.1

/-- The certified families restart at any later working anchors at their own request, with their paths, rooms, lifts and
comparisons. Source: `03-separation.tex:91–112,1211–1287,1335–1392`; `04-calculus.tex:46–77,93–158`. -/
theorem trackedHistories_starts (own : PacketRegimeWitness C) (later : (P.trackedHistories S regime within).LaterFamilies)
    (targets : (P.trackedHistories S regime within).TargetFamilies)
    (probes : (P.trackedHistories S regime within).ProbesAndAims) :
    CertifiedFamilyStartRestrictions ((P.trackedHistories S regime within).production own later targets probes) := by
  rintro _ old s anchor ⟨a, rfl, held⟩ - moved start
  obtain ⟨O, box, T⟩ := held.strips
  obtain ⟨p, low, high, power⟩ := held.power
  obtain ⟨A, flags, TA, angularA, taylorA, threshold, -, cut⟩ := T.exists_restarted held.angular held.taylor
    (fun i => (old.evaluation i).flag) anchor moved ⟨[]⟩ fun _ _ used => (List.not_mem_nil used).elim
  have path (i : ℕ) : (A.test i).path = (old.family.test i).path := (cut i).2.path
  have kept : A.threshold = old.family.threshold := threshold
  have startOld (i : ℕ) : (old.family.test i).geometry.commonStart ≤ (A.test i).geometry.commonStart := by
    rw [(cut i).2.start, (old.family.test i).geometry_backstep]
    exact sub_le_sub_right (moved i) _
  obtain ⟨E, bounds, tracked, lifts, -⟩ := TA.exists_evaluation P.answers a angularA taylorA low high
    (fun i => (cut i).2.sidePower.trans (power i)) flags (fun i => by
      rw [(cut i).1, path i]
      exact held.lifts i)
  obtain ⟨controls⟩ := familyControls_of_angular angularA
  have forward : A.UniformClockFreeThresholds := by
    intro G clockFree names s below
    obtain ⟨N, ready⟩ := old.forward G clockFree (kept ▸ names) s below
    refine ⟨N, fun q late u past => ?_⟩
    rw [path q]
    refine ready q late u ?_
    rw [(cut q).2.anchor] at past
    linarith [moved q]
  refine ⟨selectTracked S regime within a bounds tracked forward (fun e used => old.clock_split e (kept ▸ used)) controls
    (tendsto_atTop_mono (fun q => (moved q).trans (cut q).2.anchor.ge) old.anchors_far) (fun q j u past => by
      rw [path q]
      exact old.rate q j u ((startOld q).trans_lt past)), ⟨a, rfl, tracked⟩, fun i => ?_,
    fun i => (lifts i).trans (cut i).1, kept⟩
  rw [start i]
  exact (cut i).2

#print axioms trackedHistories_later
#print axioms trackedHistories_starts

end OwnAnswers

end Hilbert16.CleanRoom.JointGrowth
