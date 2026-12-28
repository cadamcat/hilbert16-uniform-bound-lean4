import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.TunedFreePath
/-! # Tests on another path with the same ray

The angular rooms of a test read its path on the ray after their common start. Two paths with the same free logarithms,
the same anchor and marks and the same real backgrounds after this start carry the same rooms, determinations, controls
and flag values. So a test which is built later on a path with its own background before the start is a test on the
path which was selected first.
Source: `02-flags.tex:288–364`; `03-separation.tex:91–112`; `04-calculus.tex:34–77,223–241`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology ContDiff

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type}

/-- The second path has the free logarithms, the anchor and the marks of the first one, and its real backgrounds and
logarithms after a column. Source: `02-flags.tex:288–364`; `03-separation.tex:106–112`. -/
structure AgreesAfter (P Q : FreePath F) (s : ℝ) : Prop where
  free : Q.freeLog = P.freeLog
  anchor : Q.anchor = P.anchor
  marks : Q.uncappedAnchor = P.uncappedAnchor
  real : ∀ l, Q.referenceLog (F.freeNode l) = P.referenceLog (F.freeNode l)
  background : ∀ u, s < u → Q.referenceBackground u = P.referenceBackground u
  logs : ∀ i u, s < u → Q.referenceLog i u = P.referenceLog i u

/-- The free logarithms and the backgrounds at a column determine all logarithms there.
Source: `02-flags.tex:289–364`. -/
theorem referenceLog_eq_at {P Q : FreePath F} (free : Q.freeLog = P.freeLog) {t : ℝ}
    (background : Q.referenceBackground t = P.referenceBackground t) (pastQ : Q.start < t) (pastP : P.start < t)
    (i : Fin m) : Q.referenceLog i t = P.referenceLog i t := by
  suffices all : ∀ distance (i : Fin m), m - i.val = distance → Q.referenceLog i t = P.referenceLog i t from all _ i rfl
  intro distance
  induction distance using Nat.strong_induction_on with
  | h distance earlier =>
    intro i hi
    by_cases independent : i ∈ range F.freeNode
    · obtain ⟨l, rfl⟩ := independent
      rw [P.free_agreement l t pastP, Q.free_agreement l t pastQ, free]
    · rw [P.dependent_agreement i t pastP independent, Q.dependent_agreement i t pastQ independent, background]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases later : i < j
      · have next : m - j.val < distance := by
          have := j.isLt
          have := Fin.lt_def.mp later
          omega
        rw [earlier _ next j rfl]
      · simp only [F.triangular i j (le_of_not_gt later), zero_mul]

namespace AgreesAfter

variable {P Q : FreePath F} {s : ℝ}

theorem of_backgrounds (free : Q.freeLog = P.freeLog) (anchor : Q.anchor = P.anchor)
    (marks : Q.uncappedAnchor = P.uncappedAnchor)
    (real : ∀ l, Q.referenceLog (F.freeNode l) = P.referenceLog (F.freeNode l))
    (background : ∀ u, s < u → Q.referenceBackground u = P.referenceBackground u) (startP : P.start ≤ s)
    (startQ : Q.start ≤ s) : AgreesAfter P Q s :=
  ⟨free, anchor, marks, real, background, fun i u past =>
    referenceLog_eq_at free (background u past) (startQ.trans_lt past) (startP.trans_lt past) i⟩

theorem later {s' : ℝ} (h : AgreesAfter P Q s) (le : s ≤ s') : AgreesAfter P Q s' :=
  { h with
    background := fun u past => h.background u (le.trans_lt past)
    logs := fun i u past => h.logs i u (le.trans_lt past) }

theorem germ (h : AgreesAfter P Q s) (i : Fin m) {u : ℝ} (past : s < u) : Q.referenceLog i =ᶠ[𝓝 u] P.referenceLog i := by
  filter_upwards [Ioi_mem_nhds past] with v hv
  exact h.logs i v hv

theorem rate (h : AgreesAfter P Q s) (i : Fin m) {u : ℝ} (past : s < u) : Q.rate i u = P.rate i u :=
  (h.germ i past).deriv_eq

theorem rate_deriv (h : AgreesAfter P Q s) (i : Fin m) {u : ℝ} (past : s < u) :
    deriv (Q.rate i) u = deriv (P.rate i) u := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioi_mem_nhds past] with v hv
  exact h.rate i hv

theorem scale (h : AgreesAfter P Q s) (i : Fin m) {u : ℝ} (past : s < u) : Q.scale i u = P.scale i u :=
  congrArg Real.exp (h.logs i u past)

theorem joinCost (h : AgreesAfter P Q s) (i : Fin m) {u : ℝ} (past : s < u) : Q.joinCost i u = P.joinCost i u := by
  unfold FreePath.joinCost
  rw [h.scale i past, h.rate i past]

theorem jets (h : AgreesAfter P Q s) (i : Fin m) (r : ℕ) {u : ℝ} (past : s < u) :
    realJet r (fun v => (Q.referenceLog i v : ℂ)) u = realJet r (fun v => (P.referenceLog i v : ℂ)) u := by
  have g : (fun v => (Q.referenceLog i v : ℂ)) =ᶠ[𝓝 u] fun v => (P.referenceLog i v : ℂ) :=
    (h.germ i past).fun_comp fun x : ℝ => (x : ℂ)
  simp only [realJet, ← iteratedDeriv_eq_iterate]
  exact g.iteratedDeriv_eq r

theorem gap_jets (h : AgreesAfter P Q s) (i l : Fin m) (r : ℕ) {u : ℝ} (past : s < u) :
    realJet r (fun v => ((Q.referenceLog i v - Q.referenceLog l v : ℝ) : ℂ)) u =
      realJet r (fun v => ((P.referenceLog i v - P.referenceLog l v : ℝ) : ℂ)) u := by
  have g : (fun v => ((Q.referenceLog i v - Q.referenceLog l v : ℝ) : ℂ)) =ᶠ[𝓝 u]
      fun v => ((P.referenceLog i v - P.referenceLog l v : ℝ) : ℂ) := by
    filter_upwards [Ioi_mem_nhds past] with v hv
    rw [h.logs i v hv, h.logs l v hv]
  simp only [realJet, ← iteratedDeriv_eq_iterate]
  exact g.iteratedDeriv_eq r

theorem exceptional (h : AgreesAfter P Q s) (j : Fin m) : Q.enteringExceptional j = P.enteringExceptional j := by
  unfold FreePath.enteringExceptional FreePath.exceptional
  simp only [h.marks]

/-- Numerical expressions have the same values after the column. -/
theorem eval (h : AgreesAfter P Q s) {u : ℝ} (past : s < u) (e : RateExpression m) : e.eval Q u = e.eval P u := by
  induction e with
  | constant c => rfl
  | logarithm j => exact h.logs j u past
  | scale j => exact h.scale j past
  | speed j => exact h.rate j past
  | sinceAnchor => simp only [RateExpression.eval, h.anchor]
  | add a c ha hc => simp only [RateExpression.eval, ha, hc]
  | mul a c ha hc => simp only [RateExpression.eval, ha, hc]
  | inv a ha => simp only [RateExpression.eval, ha]
  | exp a ha => simp only [RateExpression.eval, ha]
  | log a ha => simp only [RateExpression.eval, ha]

theorem ready (h : AgreesAfter P Q s) {u : ℝ} (past : s < u) (H : RateThreshold m) : H.Ready Q u ↔ H.Ready P u :=
  forall₂_congr fun e _ => by rw [h.eval past e.1]

end AgreesAfter

/-- The same angular geometry on a path with the same ray after the common start.
Source: `02-flags.tex:288–305,581–697,793–834`; `03-separation.tex:91–112`. -/
def _root_.Hilbert16.Blueprint.AngularGeometry.onRay {P Q : FreePath F} (G : AngularGeometry P)
    (h : AgreesAfter P Q G.commonStart) (start : Q.start ≤ G.commonStart) (whole : Q.domain = univ) :
    AngularGeometry Q := by
  have past {sign : Bool} {j : Fin m} {u : ℝ} (hu : (G.room sign j).start < u) : G.commonStart < u :=
    (G.common_start sign j).ge.trans_lt hu
  have pastRoom {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (G.room sign j).domain) : G.commonStart < z.re := past hz.1
  exact {
    room := G.room
    commonStart := G.commonStart
    common_start := G.common_start
    path_start := start
    determination := fun sign j =>
      let d := G.determination sign j
      ⟨d.domain, d.domain_open, d.background, d.background_smooth, d.logarithm, d.logarithm_smooth,
        (fun z hz i => by simpa only [h.free] using d.free_identity z hz i), d.dependency_identity⟩
    domain_inside := G.domain_inside
    path_domain := fun _ _ => whole ▸ subset_univ _
    sideWeight := G.sideWeight
    sideWeight_positive := G.sideWeight_positive
    sideWeight_large := G.sideWeight_large
    dependency_dominance := G.dependency_dominance
    sidePower := G.sidePower
    sidePower_lower := G.sidePower_lower
    sidePower_upper := G.sidePower_upper
    epsilon := G.epsilon
    epsilon_positive := G.epsilon_positive
    constant := G.constant
    constant_positive := G.constant_positive
    bufferPower := G.bufferPower
    error := G.error
    jetOrder := G.jetOrder
    polylogPower := G.polylogPower
    reference_diverges := fun j => (G.reference_diverges j).congr' (by
      filter_upwards [eventually_gt_atTop G.commonStart] with u hu
      exact (h.logs j u hu).symm)
    rate_diverges := fun j => (G.rate_diverges j).congr' (by
      filter_upwards [eventually_gt_atTop G.commonStart] with u hu
      exact (h.rate j hu).symm)
    gap_diverges := fun i j ordered => (G.gap_diverges i j ordered).congr' (by
      filter_upwards [eventually_gt_atTop G.commonStart] with u hu
      rw [h.logs i u hu, h.logs j u hu])
    reference_positive := fun sign j i u hu => by
      rw [h.logs i u (past hu)]
      exact G.reference_positive sign j i u hu
    real_rate_bounds := fun sign j i u hu => by
      rw [h.logs i u (past hu), h.rate i (past hu)]
      exact G.real_rate_bounds sign j i u hu
    real_rate_order := fun sign j i l u hu order => by
      rw [h.rate i (past hu), h.rate l (past hu)]
      exact G.real_rate_order sign j i l u hu order
    real_gap_bounds := fun sign j i l u hu order => by
      rw [h.logs i u (past hu), h.rate i (past hu), h.logs l u (past hu), h.rate l (past hu)]
      exact G.real_gap_bounds sign j i l u hu order
    relative_gap_speed := fun sign j i next u hu => by
      rw [h.logs i u (past hu), h.rate i (past hu), h.logs _ u (past hu), h.rate ⟨i.val + 1, next⟩ (past hu)]
      exact G.relative_gap_speed sign j i next u hu
    reference_jet_bounds := fun sign j i r u positive low hu => by
      rw [h.jets i r (past hu), h.logs i u (past hu)]
      exact G.reference_jet_bounds sign j i r u positive low hu
    gap_jet_bounds := fun sign j i l r u order positive low hu => by
      rw [h.gap_jets i l r (past hu), h.logs i u (past hu), h.logs l u (past hu)]
      exact G.gap_jet_bounds sign j i l r u order positive low hu
    second_rate_small := fun sign j i u hu => by
      rw [h.rate_deriv i (past hu), h.rate i (past hu)]
      exact G.second_rate_small sign j i u hu
    angular_width := fun sign j z hz => by
      rw [h.rate j (pastRoom hz)]
      exact G.angular_width sign j z hz
    angular_real := fun sign j i z order hz => by
      rw [h.logs i z.re (pastRoom hz)]
      exact G.angular_real sign j i z order hz
    angular_imaginary := fun sign j i z order hz => by
      rw [h.rate i (pastRoom hz)]
      exact G.angular_imaginary sign j i z order hz
    angular_gap := fun sign j i l z order next hz => by
      rw [h.rate i (pastRoom hz), h.rate l (pastRoom hz)]
      exact G.angular_gap sign j i l z order next hz
    angular_speed := fun sign j i z order hz => by
      rw [h.rate i (pastRoom hz)]
      exact G.angular_speed sign j i z order hz
    vertical_real_speed := fun sign j i z order hz => by
      rw [h.rate i (pastRoom hz)]
      exact G.vertical_real_speed sign j i z order hz
    horizontal_phase := fun sign j => by
      obtain ⟨c, U, bound⟩ := G.horizontal_phase sign j
      refine ⟨c, U, fun z hz late => ?_⟩
      rw [h.logs j z.re (pastRoom hz)]
      exact bound z hz late
    free_path_jets := fun sign j l r z order low hz => by
      rw [h.free, h.logs _ z.re (pastRoom hz)]
      exact G.free_path_jets sign j l r z order low hz
    collar_width_lower := fun sign j u hu => by
      rw [h.rate j (past hu)]
      exact G.collar_width_lower sign j u hu
    collar_width_upper := fun sign j u hu => by
      rw [h.rate j (past hu)]
      exact G.collar_width_upper sign j u hu
    collar_width_quarter := fun sign j u hu => by
      rw [h.rate j (past hu)]
      exact G.collar_width_quarter sign j u hu
    side_width_lower := fun sign j u hu => by
      rw [h.rate j (past hu), h.logs j u (past hu)]
      exact G.side_width_lower sign j u hu
    rates_positive := fun sign j u hu => by
      rw [h.rate j (past hu)]
      exact G.rates_positive sign j u hu
    good_equation := fun sign j u hu => by
      rw [h.rate j (past hu)]
      exact G.good_equation sign j u hu
    good_phase := G.good_phase
    sideDefining := G.sideDefining
    side_equation := G.side_equation
    side_approximation := G.side_approximation
    good_cost := fun sign j z hz => by
      rw [h.joinCost j (pastRoom hz.1)]
      exact G.good_cost sign j z hz
    retained_buffer := fun sign j i z order hz => by
      rw [h.scale i (pastRoom hz), h.logs i z.re (pastRoom hz)]
      exact G.retained_buffer sign j i z order hz
    side_buffer := fun sign j z hz => by
      rw [h.scale j (pastRoom hz.1), h.logs j z.re (pastRoom hz.1)]
      exact G.side_buffer sign j z hz
    later_ratio := G.later_ratio
    later_join_cost := fun sign j i z order hz => by
      rw [h.joinCost j (pastRoom hz.1)]
      exact G.later_join_cost sign j i z order hz
    exceptional_speed_bound := fun sign j positive z hz => by
      rw [h.rate _ (pastRoom hz), h.exceptional j]
      exact G.exceptional_speed_bound sign j positive z hz
    exceptional_large_speed := fun sign j positive u hu => by
      rw [h.exceptional j, h.anchor, h.rate _ (past hu)]
      exact G.exceptional_large_speed sign j positive u hu
    entering_boundary := G.entering_boundary
    contours_nested := G.contours_nested
    inward_positive := G.inward_positive
    inward_buffer := fun sign j z hz below => by
      rw [h.scale j (pastRoom hz), h.logs j z.re (pastRoom hz)]
      exact G.inward_buffer sign j z hz below
    entering_overlap := G.entering_overlap
    fringe_overlap := G.fringe_overlap
    first_lower := G.first_lower
    root_ray := G.root_ray }

/-- A controlled background may take other reference jets where its domain does not read them.
Source: `02-flags.tex:352–364`. -/
theorem _root_.Hilbert16.Blueprint.ControlledBackground.exists_otherReference {N : ℕ} (c : ControlledBackground N) (s : ℝ)
    (reference : ℝ → ℂ) (smooth : ContDiff ℝ (N + 1) reference) (same : ∀ u, s < u → reference u = c.reference u) :
    ∃ c' : ControlledBackground N, c'.domain = c.domain ∩ {z | s < z.re} ∧ c'.value = c.value ∧
      c'.reference = reference ∧ c'.constant = c.constant := by
  have jets (a : ℕ) (u : ℝ) (past : s < u) : realJet a reference u = realJet a c.reference u := by
    have g : reference =ᶠ[𝓝 u] c.reference := by
      filter_upwards [Ioi_mem_nhds past] with v hv
      exact same v hv
    simp only [realJet, ← iteratedDeriv_eq_iterate]
    exact g.iteratedDeriv_eq a
  have column (u v : ℝ) : ((u : ℂ) + Complex.I * v).re = u := by simp
  refine ⟨{
    domain := c.domain ∩ {z | s < z.re}
    domain_open := c.domain_open.inter (isOpen_lt continuous_const Complex.continuous_re)
    reference := reference
    value := c.value
    smooth := c.smooth.mono inter_subset_left
    reference_smooth := smooth
    constant := c.constant
    constant_positive := c.constant_positive
    comparison := fun a low u v inside => ?_
    real_jet_bound := fun a low u ⟨v, inside⟩ => ?_ }, rfl, rfl, rfl, rfl⟩
  · have past : s < u := by simpa only [mem_setOf_eq, column] using inside.2
    have taylor : realTaylor N reference u = realTaylor N c.reference u := by
      funext w
      unfold realTaylor
      exact Finset.sum_congr rfl fun h _ => by rw [jets h u past]
    rw [taylor]
    exact c.comparison a low u v inside.1
  · have past : s < u := by simpa only [mem_setOf_eq, column] using inside.2
    rw [jets a u past]
    exact c.real_jet_bound a low u ⟨v, inside.1⟩

/-- The same test on a path with the same ray after its rooms begin. -/
def _root_.Hilbert16.Blueprint.PacketTest.onRay (T : PacketTest F n b R) {Q : FreePath F}
    (h : AgreesAfter T.path Q T.geometry.commonStart) (start : Q.start ≤ T.geometry.commonStart)
    (whole : Q.domain = univ) : PacketTest F n b R where
  path := Q
  ordinary := T.ordinary
  workingAnchor := T.workingAnchor
  working_anchor_after_tuning := h.anchor.trans_le T.working_anchor_after_tuning
  geometry := T.geometry.onRay h start whole
  geometry_order := T.geometry_order
  side_weight_guard := T.side_weight_guard
  join_epsilon_guard := T.join_epsilon_guard
  full_ordinary_range := T.full_ordinary_range
  backstep_room := T.backstep_room
  path_backstep := start.trans T.geometry_backstep.le
  geometry_backstep := T.geometry_backstep

/-- A controlled family on other paths with the same rays after its rooms begin. The rooms, the determinations, the
ordinary tests, the threshold and the controls are the same.
Source: `02-flags.tex:288–364`; `03-separation.tex:91–112`; `04-calculus.tex:46–77`. -/
theorem _root_.Hilbert16.Blueprint.ControlledPacketTests.exists_onRays (A : ControlledPacketTests F b R ι) (Q : ι → FreePath F)
    (h : ∀ i, AgreesAfter (A.test i).path (Q i) (A.test i).geometry.commonStart)
    (start : ∀ i, (Q i).start ≤ (A.test i).geometry.commonStart) (whole : ∀ i, (Q i).domain = univ) :
    ∃ B : ControlledPacketTests F b R ι, (∀ i, B.test i = (A.test i).onRay (h i) (start i) (whole i)) ∧
      B.threshold = A.threshold := by
  let T (i : ι) := (A.test i).onRay (h i) (start i) (whole i)
  have after (i : ι) {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).domain) :
      (A.test i).geometry.commonStart < z.re := ((A.test i).geometry.common_start sign j).ge.trans_lt hz.1
  have controls (i : ι) (sign : Bool) (j l : Fin m) := ControlledBackground.exists_otherReference
    (A.backgroundControl i sign j l) (A.test i).geometry.commonStart (fun u => ((Q i).referenceBackground u l : ℂ))
    (Complex.ofRealCLM.contDiff.comp ((contDiff_pi.mp (Q i).referenceBackground_smooth l).of_le (by
      exact_mod_cast le_top))) (fun u past => by rw [A.background_reference, (h i).background u past])
  choose B domain value reference constant using controls
  refine ⟨{
    test := T
    ordinary_forward_strip := A.ordinary_forward_strip
    ordinary_room_width := A.ordinary_room_width
    startFloor := A.startFloor
    start_floor := fun i sign j positive => by
      change (Q i).anchor - A.startFloor ≤ _
      rw [(h i).anchor]
      exact A.start_floor i sign j positive
    anchorFloor := A.anchorFloor
    anchor_floor := fun i => (A.anchor_floor i).trans_eq (h i).anchor.symm
    polylogBound := A.polylogBound
    polylog_bound := A.polylog_bound
    bufferBound := A.bufferBound
    buffer_bound := A.buffer_bound
    free_rules := fun i => ?_
    cap_control := capControl_of_free A.cap_control T id (fun i => (h i).real) fun _ => le_rfl
    commonBound := A.commonBound
    commonBound_positive := A.commonBound_positive
    smallJets := A.smallJets
    threshold := A.threshold
    logarithm_comparisons := A.logarithm_comparisons
    speed_comparisons := A.speed_comparisons
    gap_comparisons := A.gap_comparisons
    speed_gap_comparisons := A.speed_gap_comparisons
    comparisons_diverge := fun i e used => (A.comparisons_diverge i e used).congr' (by
      filter_upwards [eventually_gt_atTop (A.test i).geometry.commonStart] with u past
      exact ((h i).eval past e.1).symm)
    ordinary_jet_bound := A.ordinary_jet_bound
    positive_jet_small := fun L i j a positive low u hu late near =>
      A.positive_jet_small L i j a positive low u hu late (by rw [← (h i).anchor]; exact near)
    backgroundControl := B
    background_domain := fun i sign j l z hz => by
      rw [domain]
      exact ⟨A.background_domain i sign j l hz, after i hz.1⟩
    background_value := fun i sign j l z hz => by
      rw [value]
      exact A.background_value i sign j l hz
    background_reference := fun i sign j l u => by rw [reference]; rfl
    background_bound := fun i sign j l => (constant i sign j l).trans_le (A.background_bound i sign j l)
    geometry_bound := A.geometry_bound
    geometry_error := A.geometry_error
    geometry_error_bound := A.geometry_error_bound
    individual_return := A.individual_return
    ordinary_room_growth := ?_
    ordinary_room_drift := A.ordinary_room_drift
    ordinary_derivative_taylor := A.ordinary_derivative_taylor }, fun _ => rfl, rfl⟩
  · obtain ⟨S, q, back, tuning, rules⟩ := A.free_rules i
    exact ⟨S, q, back, tuning, fun l => GlobalFreeNodeRule.of_same_free (h i).free (h i).anchor
      (fun l => congrFun (h i).marks _) (h i).real (rules l)⟩
  · obtain ⟨K, bound⟩ := A.ordinary_room_growth
    refine ⟨K, fun i sign j z hz late ready => ?_⟩
    have old := bound i sign j z hz late (((h i).ready (after i hz) A.threshold).mp ready)
    change _ ≤ K * (_ + (Q i).enteringExceptional j)
    rw [(h i).exceptional j]
    exact old

/-- The flag values of a test on another path with the same ray. -/
def _root_.Hilbert16.Blueprint.PacketFlagEvaluation.onRay {T : PacketTest F n b R} (E : PacketFlagEvaluation C T) {Q : FreePath F}
    (h : AgreesAfter T.path Q T.geometry.commonStart) (start : Q.start ≤ T.geometry.commonStart)
    (whole : Q.domain = univ) : PacketFlagEvaluation C (T.onRay h start whole) :=
  PacketFlagEvaluation.onRetainedSubrooms E (by
    funext z
    change Fin.append _ _ = Fin.append _ fun j => Complex.exp (Q.freeLog z j)
    rw [h.free]
    rfl) (fun _ _ => Subset.rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)

#print axioms AngularGeometry.onRay
#print axioms ControlledPacketTests.exists_onRays
#print axioms PacketFlagEvaluation.onRay

end Hilbert16.CleanRoom
