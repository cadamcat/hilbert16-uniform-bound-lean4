import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AimedFamily
import Hilbert16.CleanRoom.Calculus.AimedProfiles
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.TrackedTests
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.RequestRooms.AngularRooms
/-! # The histories and the target families of a served chart

The states of the scalar of the frame are the tracked tests at answered requests. They continue on their own paths, and
the late targets of every planned request lie on tracked tests with the estimates of the answer. So the scalar of the
frame has an availability with these histories. Families through targets at their anchors and at a receding lead after
their anchors are taken inside every affine subspace which contains the targets.
Source: `02-flags.tex:288–407,429–487,581–697`; `03-separation.tex:78–112,142–172,1107–1115,1131–1166,1211–1299,1335–1392`;
`04-calculus.tex:34–77,95–158,223–241,288–304,663–694,704–794`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.OneRateLayers.PathSupply Hilbert16.FramePolynomial Hilbert16.PacketCalculus
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {R W : PacketRequest m n k b} {ι : Type} {growth : PacketRequest m n k b → ℝ}

/-! ### Targets -/

/-- The free coordinates of a target are the scales of the free nodes. Source: `03-separation.tex:78–112`. -/
theorem _root_.Hilbert16.Blueprint.PacketTargets.free_point (T : PacketTargets C R) (q : ℕ) (l : Fin k) :
    T.point q (Fin.natAdd n l) = T.flag.scale q (F.freeNode l) := by
  have h := (C.flag_identity true T.firstBand (T.lift q) _ (T.logarithm q) (T.background q)).1 l
  have real : (T.logarithm q (F.freeNode l)).value = ((T.logarithm q (F.freeNode l)).value.re : ℂ) :=
    Complex.ext rfl (T.logarithm_real q _)
  rw [T.flag_scale]
  rw [real, ← Complex.ofReal_exp] at h
  exact (Complex.ofReal_injective h).symm

/-- A target is its ordinary part with the scales of the free nodes. -/
theorem _root_.Hilbert16.Blueprint.PacketTargets.point_eq (T : PacketTargets C R) (q : ℕ) :
    Fin.append (fun j => T.point q (Fin.castAdd k j)) (fun l => T.flag.scale q (F.freeNode l)) = T.point q := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun l => ?_) j
  · rw [Fin.append_left]
  · rw [Fin.append_right, T.free_point]

namespace AimedTests

variable {x : ℕ → Space n} {p : ℕ → Space k} {lead : ℕ → ℝ}

/-- The complex input of a test at the time of its point. -/
theorem input (X : AimedTests V near W x p lead) (positive : ∀ q l, 0 < p q l) (q : ℕ) :
    (X.family.test q).input ((X.time q : ℝ) : ℂ) = fun j => ((Fin.append (x q) (p q) j : ℝ) : ℂ) := by
  unfold PacketTest.input time
  rw [X.value, X.through]
  funext j
  refine Fin.addCases (fun i => ?_) (fun l => ?_) j
  · rw [Fin.append_left, Fin.append_left]
  · rw [Fin.append_right, Fin.append_right, X.hits, ← Complex.ofReal_exp, Real.exp_log (positive q l)]

theorem clock_free (X : AimedTests V near W x p lead) : ∀ e ∈ X.family.threshold.comparisons, e.1.ClockFree :=
  fun e used => RateGapExpression.clockFree (X.common e used)

/-- The comparisons diverge along the working anchors. Source: `03-separation.tex:1335–1392`. -/
theorem anchors_far (X : AimedTests V near W x p lead) : ∀ e ∈ X.family.threshold.comparisons,
    Tendsto (fun q => e.1.eval (X.family.test q).path (X.family.test q).workingAnchor) atTop atTop := by
  refine fun e used => tendsto_atTop.mpr fun level => ?_
  obtain ⟨N, ready⟩ := X.forward ⟨[(e.1, level)]⟩ (fun d here => ⟨e, used, by rw [List.mem_singleton.mp here]⟩) 0
    (by linarith [W.backstep_positive])
  filter_upwards [eventually_ge_atTop N] with q late
  exact ready q late _ (sub_zero _).le (e.1, level) (List.mem_singleton.mpr rfl)

/-- Common angular controls of the tests. Source: `03-separation.tex:91–112,1335–1374`; `02-flags.tex:286–291,581–727`. -/
theorem controls (X : AimedTests V near W x p lead) : Nonempty (UniformFamilyControls X.family) := by
  obtain ⟨P, _, rooms⟩ := X.angular
  exact ⟨{
    start := 0
    start_bound := fun q => (X.family.test q).geometry_backstep.le.trans ((le_max_right _ _).trans (le_max_left _ _))
    path_bound := fun q => (X.family.test q).path_backstep.trans (le_max_left _ _)
    polylogPower := X.family.polylogBound
    polylog_bound := X.family.polylog_bound
    bufferPower := X.family.bufferBound
    buffer_bound := X.family.buffer_bound
    sideWeight := P.side
    side_weight_bound := fun q => (rooms q).2.1.le
    epsilon := W.maximumJoinEpsilon
    epsilon_positive := W.maximumJoinEpsilon_positive
    epsilon_fixed := fun q j => congrFun (X.joins q) j }⟩

end AimedTests

/-! ### The estimates of an answer on its own family -/

/-- An answer evaluates every tracked family of its request, on the family itself.
Source: `03-separation.tex:78–205,1335–1392`; `04-calculus.tex:46–77,95–127,223–241`. -/
theorem Tracked.exists_evaluation (P : ScalarAnswers V.carrier C growth) (a : P.Answer)
    {A : ControlledPacketTests F b (P.working a) ι} {O : StripTests n b ι} {box : Set (ComplexSpace n)}
    (T : Tracked V near A O box) (angular : A.InAngularRooms)
    (taylor : Nonempty (OrdinaryTaylorControl A (P.working a).taylorOrder)) {p : ℝ} (low : 2 < p) (high : p ≤ V.power)
    (power : ∀ i, (A.test i).geometry.sidePower = p) (seed : ∀ i, PacketFlagEvaluation C (A.test i))
    (lifts : ∀ i, (seed i).lift = V.mark (A.test i).path.freeLog) :
    ∃ (E : ∀ i, PacketEvaluation C (A.test i)) (_ : DifferentiatedPacketBounds A E), TrackedFamily V near growth A E ∧
      (∀ i, (E i).lift = (seed i).lift) ∧ ∃ H : RateThreshold m,
        (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
        ∀ i (z : ℂ), (A.test i).InWindow H z.re → (A.test i).CoverAt (E i).domain (E i).backgroundRawDomain z := by
  obtain ⟨Y, family, held, -⟩ := T.reply P a angular taylor low high power seed lifts
  have own (i : ι) : (Y.evaluation i).lift = (seed i).lift := funext fun sign => funext fun j => Y.lifts i sign j
  have moved : ∀ (B : ControlledPacketTests F b (P.working a) ι) (_ : Y.family = B),
      ∃ (E : ∀ i, PacketEvaluation C (B.test i)) (_ : DifferentiatedPacketBounds B E), TrackedFamily V near growth B E ∧
        (∀ i, (E i).lift = (seed i).lift) ∧ ∃ H : RateThreshold m,
          (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
          ∀ i (z : ℂ), (A.test i).InWindow H z.re → (B.test i).CoverAt (E i).domain (E i).backgroundRawDomain z := by
    rintro _ rfl
    exact ⟨Y.evaluation, Y.bounds, held, own, Y.threshold, Y.threshold_expressions, Y.seed_coverage⟩
  exact moved A family

/-- The tests through given real points with the estimates of an answer. -/
theorem AimedTests.exists_evaluation {x : ℕ → Space n} {p : ℕ → Space k} {lead : ℕ → ℝ}
    (P : ScalarAnswers V.carrier C growth) (a : P.Answer) (X : AimedTests V near (P.working a) x p lead) :
    ∃ (E : ∀ q, PacketEvaluation C (X.family.test q)) (_ : DifferentiatedPacketBounds X.family E),
      TrackedFamily V near growth X.family E ∧ (∀ q, (E q).lift = (X.seed q).lift) ∧ ∃ H : RateThreshold m,
        (∀ e ∈ H.comparisons, ∃ t ∈ X.family.threshold.comparisons, e.1 = t.1) ∧
        ∀ q (z : ℂ), (X.family.test q).InWindow H z.re →
          (X.family.test q).CoverAt (E q).domain (E q).backgroundRawDomain z :=
  X.tracked.exists_evaluation P a X.angular X.taylor V.room le_rfl X.side_power X.seed X.lifts

/-! ### Tests through targets -/

/-- The first bands of the chart and of a target are the same. -/
theorem firstBand_eq (T : PacketTargets C R) : T.firstBand = V.chart.firstBand :=
  Fin.ext (T.firstBand_zero.trans V.chart.firstBand_zero.symm)

theorem AimedTests.target_lift {T : PacketTargets C R} {σ : ℕ → ℕ} {lead : ℕ → ℝ}
    (X : AimedTests V near W (fun q j => T.point (σ q) (Fin.castAdd k j)) (fun q l => T.flag.scale (σ q) (F.freeNode l)) lead)
    (q : ℕ) (sign : Bool) (band : Fin m) (zero : band.val = 0) : (X.seed q).lift sign band = T.lift (σ q) := by
  have same : band = V.chart.firstBand := Fin.ext (zero.trans V.chart.firstBand_zero.symm)
  rw [same, X.real_lift, T.point_eq, V.lift _ (T.point_admissible _), T.lift_real]

/-- The late targets of a planned request over a room service lie on tracked tests, at their anchors.
Source: `02-flags.tex:288–407,581–697`; `03-separation.tex:78–112,1211–1287,1335–1381`; `04-calculus.tex:34–77,704–794`. -/
theorem exists_testsAtTargets (S : RoomService V near) (regime : PacketRegimeWitness C₀) (within : R.ordinary.larger ⊆ near)
    (below : S.Below R) (T : PacketTargets C R) : ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Nonempty (AimedTests V near R (fun q j => T.point (σ q) (Fin.castAdd k j))
        (fun q l => T.flag.scale (σ q) (F.freeNode l)) (fun _ => 0)) := by
  have hm : 0 < m := (Nat.zero_le _).trans_lt T.firstBand.isLt
  obtain ⟨bound, jet, taylor, under⟩ := below
  obtain ⟨window, window0, aimed⟩ := exists_aimedTests S regime R within bound jet taylor under
  obtain ⟨paths⟩ := AimedPaths.exists_atAnchors T.flag_saturated hm (B := window) window0.le
  obtain ⟨N, X⟩ := aimed (fun _ => le_rfl) paths (fun q j => T.point q (Fin.castAdd k j)) T.ordinary_range
  exact ⟨fun q => paths.index (q + N), fun a c h => paths.strict (Nat.add_lt_add_right h N), X⟩

/-- The late targets of a planned request over a room service lie on tracked tests, at a receding lead after their anchors.
Source: `02-flags.tex:288–336,429–487,581–697`; `03-separation.tex:78–112,1131–1166,1288–1299,1335–1374`;
`04-calculus.tex:34–77,704–794`. -/
theorem exists_testsBeforeTargets (S : RoomService V near) (regime : PacketRegimeWitness C₀)
    (within : R.ordinary.larger ⊆ near) (below : S.Below R) (T : PacketTargets C R) :
    ∃ (σ : ℕ → ℕ) (lead : ℕ → ℝ), StrictMono σ ∧
      (∀ q, 0 ≤ lead q) ∧ Tendsto lead atTop atTop ∧
      Nonempty (AimedTests V near R (fun q j => T.point (σ q) (Fin.castAdd k j))
        (fun q l => T.flag.scale (σ q) (F.freeNode l)) lead) := by
  have hm : 0 < m := (Nat.zero_le _).trans_lt T.firstBand.isLt
  obtain ⟨bound, jet, taylor, under⟩ := below
  obtain ⟨window, window0, aimed⟩ := exists_aimedTests S regime R within bound jet taylor under
  obtain ⟨lead, nonneg, recede, ⟨paths⟩⟩ := AimedPaths.exists_far T.flag_saturated hm (B := window) window0
  obtain ⟨N, X⟩ := aimed nonneg paths (fun q j => T.point q (Fin.castAdd k j)) T.ordinary_range
  exact ⟨fun q => paths.index (q + N), fun q => lead (q + N), fun a c h => paths.strict (Nat.add_lt_add_right h N),
    fun q => nonneg _, recede.comp (tendsto_add_atTop_nat N), X⟩

/-- Tests at their targets with the estimates of an answer form an anchor family.
Source: `02-flags.tex:288–407`; `03-separation.tex:78–112,1211–1287,1335–1392`; `04-calculus.tex:34–77,704–794`. -/
theorem exists_anchorFamily (P : ScalarAnswers V.carrier C growth) (a : P.Answer) (T : PacketTargets C (P.working a))
    {σ : ℕ → ℕ} (strict : StrictMono σ)
    (X : AimedTests V near (P.working a) (fun q j => T.point (σ q) (Fin.castAdd k j))
      (fun q l => T.flag.scale (σ q) (F.freeNode l)) (fun _ => 0)) :
    ∃ (I : IndependentAnchorTests T []) (_ : DifferentiatedPacketBounds I.family I.evaluation),
      I.family = X.family ∧ I.subsequence = σ ∧ TrackedFamily V near growth I.family I.evaluation := by
  obtain ⟨E, bounds, held, lifts, H, names, covers⟩ := X.exists_evaluation P a
  have atAnchor (q : ℕ) : X.time q = (X.family.test q).workingAnchor := by
    rw [X.working q]
    exact add_zero _
  refine ⟨{
    subsequence := σ
    strictMono := strict
    family := X.family
    evaluation := E
    comparisons := fun _ here => (List.not_mem_nil here).elim
    coverage := ⟨H, names, covers⟩
    anchor_input := fun q => ?_
    anchor_room := fun q sign => (X.family.test q).root_ray_of_anchor_le _ T.firstBand_zero sign le_rfl
    anchor_lift := fun q sign => by rw [lifts q]; exact X.target_lift q sign _ T.firstBand_zero
    anchors_far := X.anchors_far
    threshold_clockFree := X.clock_free }, bounds, rfl, rfl, held⟩
  have h := X.input (fun q l => T.flag.positive _ _) q
  rw [atAnchor q] at h
  rw [h, T.point_eq]

#print axioms exists_testsAtTargets
#print axioms exists_testsBeforeTargets
#print axioms exists_anchorFamily

end Hilbert16.CleanRoom.JointGrowth

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {ι : Type} {growth : PacketRequest m n k b → ℝ}

/-- The selected admission supplies the response and seed coverage on the literal reading. -/
theorem Tracked.exists_evaluation_of_reserved (P : PreparedScalarAnswers V.carrier C growth) (a : P.Answer)
    {B : ControlledPacketTests F b (P.admission a) ι} {O : StripTests n b ι} {box : Set (ComplexSpace n)}
    (T : Tracked V near B O box) (angular : B.InAngularRooms)
    (taylor : Nonempty (OrdinaryTaylorControl B (P.admission a).taylorOrder)) {p : ℝ} (low : 2 < p) (high : p ≤ V.power)
    (power : ∀ i, (B.test i).geometry.sidePower = p) (seed : ∀ i, PacketFlagEvaluation C ((P.reading a B).test i))
    (lifts : ∀ i, (seed i).lift = V.mark (B.test i).path.freeLog) :
    let A := P.reading a B
    ∃ (E : ∀ i, PacketEvaluation C (A.test i)) (_ : DifferentiatedPacketBounds A E), TrackedFamily V near growth A E ∧
      (∀ i, (E i).lift = (seed i).lift) ∧ ∃ H : RateThreshold m,
        (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
        ∀ i (z : ℂ), (A.test i).InWindow H z.re → (A.test i).CoverAt (E i).domain (E i).backgroundRawDomain z := by
  let A := P.reading a B
  obtain ⟨Y, family, held, -⟩ := Tracked.reply_of_reserved P a T angular taylor low high power seed lifts
  have own (i : ι) : (Y.evaluation i).lift = (seed i).lift := funext fun sign => funext fun j => Y.lifts i sign j
  have moved : ∀ (B : ControlledPacketTests F b (P.working a) ι) (_ : Y.family = B),
      ∃ (E : ∀ i, PacketEvaluation C (B.test i)) (_ : DifferentiatedPacketBounds B E), TrackedFamily V near growth B E ∧
        (∀ i, (E i).lift = (seed i).lift) ∧ ∃ H : RateThreshold m,
          (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
          ∀ i (z : ℂ), (A.test i).InWindow H z.re → (B.test i).CoverAt (E i).domain (E i).backgroundRawDomain z := by
    rintro _ rfl
    exact ⟨Y.evaluation, Y.bounds, held, own, Y.threshold, Y.threshold_expressions, Y.seed_coverage⟩
  exact moved A family

/-- Aiming the family at the admission keeps each prescribed anchor on its literal reading. -/
theorem AimedTests.exists_evaluation_of_reserved {x : ℕ → Space n} {p : ℕ → Space k} {lead : ℕ → ℝ}
    (P : PreparedScalarAnswers V.carrier C growth) (a : P.Answer) (X : AimedTests V near (P.admission a) x p lead) :
    let A := P.reading a X.family
    ∃ (E : ∀ q, PacketEvaluation C (A.test q)) (_ : DifferentiatedPacketBounds A E),
      TrackedFamily V near growth A E ∧ (∀ q, (E q).lift = (X.seed q).lift) ∧ ∃ H : RateThreshold m,
        (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
        ∀ q (z : ℂ), (A.test q).InWindow H z.re →
          (A.test q).CoverAt (E q).domain (E q).backgroundRawDomain z :=
  Tracked.exists_evaluation_of_reserved P a X.tracked X.angular X.taylor V.room le_rfl X.side_power
    (fun q => weakenFlag (X.seed q) (refines_replyReference (P.working a) (P.reserve_nonnegative a))) X.lifts

#print axioms Tracked.exists_evaluation_of_reserved
#print axioms AimedTests.exists_evaluation_of_reserved

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
