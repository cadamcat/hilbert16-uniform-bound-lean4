import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorDisks
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftStrip
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.PreparedNativeOrdinaryFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.OneRateLayers.PathSupply.Pending.CauchyBound
import Hilbert16.OneRateLayers.PathSupply.SeedBackgrounds
/-! # Strip tests over controlled rooms form a controlled family

Packet tests whose ordinary parts are strip tests form a controlled family with Taylor control, once
their paths, rooms and backgrounds have common controls and their ordinary jets are small near the
anchors. The bounds of the ordinary parts come from the common strip.
Source: `04-calculus.tex:46–77,705–711,747–786`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open scoped Topology ContDiff

section Strips

variable {n : ℕ} {b : Space n} {ι : Type} (O : StripTests n b ι)

namespace StripTests

theorem onStrip (t : ℝ) : (t : ℂ) ∈ interpolationStrip O.width := by
  change |(t : ℂ).im| < O.width
  simpa using O.width_positive

theorem real_value (i : ι) (t : ℝ) : O.value i t = fun j => (O.reference i t j : ℂ) := by
  have h := (O.test 0 i).real_agreement t (by rw [O.test_domain]; exact O.onStrip t)
  rwa [O.test_value, O.test_reference] at h

theorem holomorphic (i : ι) : AnalyticOnNhd ℂ (O.value i) (interpolationStrip O.width) := by
  have h := (O.test 0 i).holomorphic
  rwa [O.test_value, O.test_domain] at h

theorem reference_smooth (i : ι) (j : Fin n) : ContDiff ℝ ∞ fun v => (O.reference i v j : ℂ) := by
  have same : (fun v : ℝ => (O.reference i v j : ℂ)) = fun v : ℝ => O.value i v j := by
    funext v; rw [O.real_value]
  rw [same]
  refine contDiff_iff_contDiffAt.mpr fun v => ?_
  have h := (analyticAt_pi_iff.mp (O.holomorphic i v (O.onStrip v)) j).contDiffAt (n := ∞)
  exact (h.restrict_scalars ℝ).comp v Complex.ofRealCLM.contDiff.contDiffAt

theorem half_subset : interpolationStrip (O.width / 2) ⊆ interpolationStrip O.width := by
  intro z hz
  change |z.im| < O.width
  have h : |z.im| < O.width / 2 := hz
  linarith [O.width_positive]

/-- One bound for all jets up to a finite order. -/
def totalBound (N : ℕ) : ℝ := 1 + ∑ r ∈ Finset.range (N + 1), |O.jetBound r|

theorem totalBound_positive (N : ℕ) : 0 < O.totalBound N := by unfold totalBound; positivity

theorem jet_le_total {N : ℕ} (i : ι) (j : Fin n) {r : ℕ} (small : r ≤ N) (u : ℝ) :
    ‖realJet r (fun v => (O.reference i v j : ℂ)) u‖ ≤ O.totalBound N := by
  have term : |O.jetBound r| ≤ ∑ r ∈ Finset.range (N + 1), |O.jetBound r| :=
    Finset.single_le_sum (f := fun r => |O.jetBound r|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le small))
  have h := (O.jet_bound i j r u).trans (le_abs_self _)
  unfold totalBound
  linarith

/-- A window has one modulus for all positive jets up to a finite order. -/
theorem SlowAbout.window {O : StripTests n b ι} {anchor start : ι → ℝ} (h : O.SlowAbout anchor start) (N : ℕ)
    (L : ℝ) : ∃ small : VanishingModulus, ∀ i j a, 0 < a → a ≤ N → ∀ u : ℝ, start i ≤ u → |u - anchor i| ≤ L →
      ‖realJet a (fun v => (O.reference i v j : ℂ)) u‖ ≤ small.value u := by
  choose small bound using fun a : ℕ => h L (a + 1) a.succ_pos
  refine ⟨{
    value := fun u => ∑ a ∈ Finset.range N, (small a).value u
    nonnegative := fun u => Finset.sum_nonneg fun a _ => (small a).nonnegative u
    tends_zero := by
      simpa only [Finset.sum_const_zero] using tendsto_finset_sum (Finset.range N) fun a _ => (small a).tends_zero },
    fun i j a positive le u past near => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  refine (bound a i j u past near).trans ?_
  exact Finset.single_le_sum (f := fun a => (small a).value u) (fun a _ => (small a).nonnegative u)
    (Finset.mem_range.mpr (Nat.lt_of_succ_le le))

/-- Every strip test returns to the germ point. -/
theorem returns (i : ι) (U : Set (Space n)) (opened : IsOpen U) (inside : b ∈ U) :
    ∃ u₀ : ℝ, ∀ u, u₀ ≤ u → O.reference i u ∈ U := by
  have limit := (O.test 0 i).return_to_germ
  rw [O.test_value] at limit
  have real : Tendsto (O.reference i) atTop (𝓝 b) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    have h := (Complex.continuous_re.tendsto _).comp (tendsto_pi_nhds.mp limit j)
    refine h.congr fun u => ?_
    change (O.value i (u : ℂ) j).re = _
    rw [O.real_value, Complex.ofReal_re]
  exact eventually_atTop.mp (real.eventually (opened.mem_nhds inside))

end StripTests

end Strips

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- Tests with the strip functions have Taylor control of every order, in rooms of the inner half of the
strip. Source: `04-calculus.tex:46–57,705–711,747–786`. -/
theorem StripTests.taylorControl (O : StripTests n b ι) (A : ControlledPacketTests F b R ι) (M : ℕ)
    (ordinary : ∀ i, (A.test i).ordinary = O.test R.jetOrder i)
    (slow : O.SlowAbout (fun i => (A.test i).path.anchor) (fun i => (A.test i).workingAnchor - R.backstep))
    (width : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain → |z.im| < O.width / 2) :
    Nonempty (OrdinaryTaylorControl A M) := by
  let r := O.width / 4
  have widthPositive := O.width_positive
  have positive : 0 < r := by dsimp [r]; linarith
  let C := ((M + 1).factorial : ℝ) * O.bound / r ^ (M + 1)
  have cPositive : 0 < C := by have := O.bound_positive; dsimp [C]; positivity
  let K := max (O.totalBound M) C
  have reference (i : ι) : (A.test i).ordinary.real_reference = O.reference i := by
    rw [ordinary, O.test_reference]
  have value (i : ι) : (A.test i).ordinary.value = O.value i := by rw [ordinary, O.test_value]
  choose small near using fun L : ℝ => slow.window M L
  refine ⟨{
    constant := K
    constant_positive := (O.totalBound_positive M).trans_le (le_max_left _ _)
    smallJets := small
    real_jet_bound := fun i j a ha u _ _ => by
      rw [reference i]
      exact (O.jet_le_total i j ha u).trans (le_max_left _ _)
    positive_jet_small := fun L i j a ha haM u _ past window => by
      rw [reference i]
      exact near L i j a ha haM u past window
    comparison := ?_ }⟩
  intro i sign band j u v hit _
  let D := interpolationStrip O.width
  let g : ℂ → ℂ := fun z => O.value i z j
  let ref : ℝ → ℂ := fun t => (O.reference i t j : ℂ)
  have opened : IsOpen D := by
    rw [show D = (O.test 0 i).domain from (O.test_domain 0 i).symm]
    exact (O.test 0 i).domain_open
  have holomorphic : AnalyticOnNhd ℂ g D := fun z hz => analyticAt_pi_iff.mp (O.holomorphic i z hz) j
  have sameRef : ref = fun t : ℝ => g t := by
    funext t
    exact (congrFun (O.real_value i t) j).symm
  have height : |v| < O.width / 2 := by
    simpa using width i sign band ((u : ℂ) + Complex.I * v) hit
  have narrow (t : ℝ) (ht : t ∈ uIcc 0 v) : |t| < O.width / 2 := by
    have leHeight : |t| ≤ |v| := by
      rcases le_total 0 v with nonnegative | nonpositive
      · rw [uIcc_of_le nonnegative] at ht
        simpa only [abs_of_nonneg ht.1, abs_of_nonneg nonnegative] using ht.2
      · rw [uIcc_of_ge nonpositive] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos nonpositive]
        linarith [ht.1]
    exact leHeight.trans_lt height
  have disk (t : ℝ) (ht : t ∈ uIcc 0 v) : closedBall ((u : ℂ) + Complex.I * t) r ⊆ D := by
    intro z hz
    have imag := (Complex.abs_im_le_norm (z - ((u : ℂ) + Complex.I * t))).trans
      (by simpa only [mem_closedBall, dist_eq_norm] using hz)
    rw [Complex.sub_im] at imag
    have imagDiff : |z.im - t| ≤ r := by simpa using imag
    have bound := (abs_sub_abs_le_abs_sub z.im t).trans imagDiff
    change |z.im| < O.width
    dsimp [r] at bound
    linarith only [bound, narrow t ht, widthPositive]
  have segment (t : ℝ) (ht : t ∈ uIcc 0 v) : (u : ℂ) + Complex.I * t ∈ D :=
    disk t ht (mem_closedBall_self positive.le)
  have derivatives (t : ℝ) (ht : t ∈ uIcc 0 v) :
      ‖iteratedDeriv (M + 1) g ((u : ℂ) + Complex.I * t)‖ ≤ K := by
    exact (norm_iteratedDeriv_le_of_closedBall positive ((holomorphic.mono (disk t ht)).differentiableOn)
      (fun z hz => (norm_le_pi_norm (O.value i z) j).trans (O.value_bound i z (disk t ht hz)))
      (M + 1)).trans (le_max_right _ _)
  have result := holomorphic_taylor_comparison opened holomorphic.differentiableOn
    (ref := ref) (Filter.Eventually.of_forall (congrFun sameRef)) M segment derivatives 0 (Nat.zero_le M)
  rw [value i, reference i]
  simpa only [g, ref, realJet, Function.iterate_zero, id_eq, Nat.sub_zero] using result

/-- Paths with the same free logarithms have the same cap control from later cuts on. -/
theorem capControl_of_free {n' : ℕ} {b' : Space n'} {R' : PacketRequest m n' k b'} {κ : Type}
    {A : κ → PacketTest F n' b' R'} (h : FamilyCapControl A) (T : ι → PacketTest F n b R) (index : ι → κ)
    (free : ∀ i l, (T i).path.referenceLog (F.freeNode l) = (A (index i)).path.referenceLog (F.freeNode l))
    (cut : ∀ i, (A (index i)).workingAnchor - R'.backstep ≤ (T i).workingAnchor - R.backstep) :
    FamilyCapControl T := by
  intro d e c next order child run ε positive
  obtain ⟨s, paid⟩ := h d e c next order child run ε positive
  obtain ⟨l, rfl⟩ := run e le_rfl order.le
  obtain ⟨r, rfl⟩ := run c order.le le_rfl
  refine ⟨s, fun i u after ready => ?_⟩
  have logE := free i l
  have logC := free i r
  have rateE : (T i).path.rate (F.freeNode l) u = (A (index i)).path.rate (F.freeNode l) u :=
    congrArg (fun f : ℝ → ℝ => deriv f u) logE
  have rateC : (T i).path.rate (F.freeNode r) u = (A (index i)).path.rate (F.freeNode r) u :=
    congrArg (fun f : ℝ → ℝ => deriv f u) logC
  rw [logE, logC, rateE, rateC]
  exact paid (index i) u after ((cut i).trans ready)

/-- The rate and gap comparisons of a family. -/
def rateGapThreshold {n' : ℕ} {b' : Space n'} {R' : PacketRequest m n' k b'} {κ : Type}
    (A : ControlledPacketTests F b' R' κ) : RateThreshold m := by
  classical
  exact ⟨A.threshold.comparisons.filter fun e => decide (RateGapExpression e.1)⟩

theorem rateGapThreshold_shape {n' : ℕ} {b' : Space n'} {R' : PacketRequest m n' k b'} {κ : Type}
    (A : ControlledPacketTests F b' R' κ) {e : RateExpression m × ℝ} (h : e ∈ (rateGapThreshold A).comparisons) :
    RateGapExpression e.1 ∧ e ∈ A.threshold.comparisons := by
  classical
  have h' := List.mem_filter.mp h
  exact ⟨of_decide_eq_true h'.2, h'.1⟩

theorem rateGapThreshold_complete {n' : ℕ} {b' : Space n'} {R' : PacketRequest m n' k b'} {κ : Type}
    (A : ControlledPacketTests F b' R' κ) {e : RateExpression m} (h : RateGapExpression e) :
    ∃ t ∈ (rateGapThreshold A).comparisons, t.1 = e := by
  classical
  obtain ⟨t, seen, eq⟩ := h.mem_threshold A
  exact ⟨t, List.mem_filter.mpr ⟨seen, decide_eq_true (eq ▸ h)⟩, eq.symm⟩

/-- Packet tests over strip tests form a controlled family with Taylor control, once their paths, rooms and
backgrounds are controlled; its common bound is that of the strip jets and the given constants, and its polylog and
buffer exponents and its anchor floor are the given ones. Source: `04-calculus.tex:46–77,705–711,747–786`. -/
theorem exists_stripFamily_bounds (O : StripTests n b ι) (T : ι → PacketTest F n b R)
    (ordinary : ∀ i, (T i).ordinary = O.test R.jetOrder i)
    (slow : O.SlowAbout (fun i => (T i).path.anchor) (fun i => (T i).workingAnchor - R.backstep))
    (width : ∀ i sign j z, z ∈ ((T i).geometry.room sign j).domain → |z.im| < O.width / 2)
    (H : RateThreshold m) (shape : ∀ e ∈ H.comparisons, RateGapExpression e.1)
    (complete : ∀ e, RateGapExpression e → ∃ t ∈ H.comparisons, t.1 = e)
    {anchorFloor : ℝ} (floor : ∀ i, -anchorFloor ≤ (T i).path.anchor)
    (rules : ∀ i, FollowsFreeRules (T i).path) (cap : FamilyCapControl T)
    {constant bound : ℝ} (boundPositive : 0 < bound) {power buffer : ℕ} (error : VanishingModulus)
    (geometry : ∀ i, (T i).geometry.constant ≤ constant ∧ (T i).geometry.polylogPower ≤ power ∧
      (T i).geometry.bufferPower ≤ buffer ∧ ∀ u, (T i).workingAnchor - R.backstep ≤ u →
        (T i).geometry.error.value u ≤ error.value u)
    (B : ι → Bool → Fin m → Fin m → ControlledBackground R.taylorOrder)
    (background : ∀ i sign j l, (B i sign j l).constant ≤ bound ∧
      (∀ u, (B i sign j l).reference u = ((T i).path.referenceBackground u l : ℂ)) ∧
      ∀ z ∈ ((T i).geometry.room sign j).domain, z ∈ (B i sign j l).domain ∧
        (B i sign j l).value z = ((T i).geometry.determination sign j).background z l)
    (small : ℝ → VanishingModulus)
    (smallBound : ∀ L i j a, 0 < a → a ≤ R.jetOrder → ∀ u : ℝ, (T i).workingAnchor - R.backstep ≤ u →
      |u - (T i).path.anchor| ≤ L → ‖realJet a (fun v => (O.reference i v j : ℂ)) u‖ ≤ (small L).value u) :
    ∃ A : ControlledPacketTests F b R ι, A.test = T ∧ A.threshold = H ∧
      Nonempty (OrdinaryTaylorControl A R.taylorOrder) ∧
      A.commonBound = max (O.totalBound R.jetOrder) (max bound constant) ∧ A.polylogBound = power ∧
      A.bufferBound = buffer ∧ A.anchorFloor = anchorFloor ∧ A.smallJets = small ∧ A.startFloor = R.backstep ∧
      A.geometry_error = error := by
  have domainT (i : ι) : (T i).ordinary.domain = interpolationStrip O.width := by
    rw [ordinary, O.test_domain]
  have widthT (i : ι) : (T i).ordinary.halfWidth = O.width := by rw [ordinary, O.test_width]
  have valueT (i : ι) : (T i).ordinary.value = O.value i := by rw [ordinary, O.test_value]
  have referenceT (i : ι) : (T i).ordinary.real_reference = O.reference i := by
    rw [ordinary, O.test_reference]
  have derivative (i : ι) (z : ℂ) (hz : z ∈ (T i).ordinary.domain) : ‖deriv (T i).ordinary.value z‖ ≤ O.bound := by
    rw [valueT]
    exact O.slope_bound i z (domainT i ▸ hz)
  have strip (i : ι) (z : ℂ) (_ : (T i).geometry.commonStart < z.re)
      (_ : (T i).workingAnchor - R.backstep ≤ z.re) (h : |z.im| < (T i).ordinary.halfWidth) :
      z ∈ (T i).ordinary.domain := by
    rw [domainT]
    rw [widthT] at h
    exact h
  have roomWidth (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) (hz : z ∈ ((T i).geometry.room sign j).domain) :
      |z.im| < (T i).ordinary.halfWidth := by
    rw [widthT]
    linarith [width i sign j z hz, O.width_positive]
  have disks (i : ι) (sign : Bool) (j : Fin m) (u v : ℝ)
      (hit : (u : ℂ) + Complex.I * v ∈ ((T i).geometry.room sign j).domain) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (w : ℂ) (hw : w ∈ closedBall ((u : ℂ) + (t : ℂ) * (Complex.I * v)) (O.width / 4)) :
      w ∈ (T i).ordinary.domain ∧ ‖deriv (T i).ordinary.value w‖ ≤ O.bound := by
    have height : |v| < O.width / 2 := by simpa using width i sign j _ hit
    have center : ((u : ℂ) + (t : ℂ) * (Complex.I * v)).im = t * v := by simp
    have close := (Complex.abs_im_le_norm (w - ((u : ℂ) + (t : ℂ) * (Complex.I * v)))).trans
      (by simpa only [mem_closedBall, dist_eq_norm] using hw)
    rw [Complex.sub_im, center] at close
    have small : |t * v| ≤ |v| := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.2
    have difference := abs_sub_abs_le_abs_sub w.im (t * v)
    have member : w ∈ (T i).ordinary.domain := by
      rw [domainT]
      change |w.im| < O.width
      linarith only [height, close, small, difference, O.width_positive]
    exact ⟨member, derivative i w member⟩
  let A : ControlledPacketTests F b R ι := {
    test := T
    ordinary_forward_strip := strip
    ordinary_room_width := roomWidth
    startFloor := R.backstep
    start_floor := fun i sign j _ => by
      rw [(T i).geometry.common_start sign j, (T i).geometry_backstep]
      exact sub_le_sub_right (T i).working_anchor_after_tuning _
    anchorFloor := anchorFloor
    anchor_floor := floor
    polylogBound := power
    polylog_bound := fun i => (geometry i).2.1
    bufferBound := buffer
    buffer_bound := fun i => (geometry i).2.2.1
    free_rules := rules
    cap_control := cap
    commonBound := max (O.totalBound R.jetOrder) (max bound constant)
    commonBound_positive := boundPositive.trans_le ((le_max_left _ _).trans (le_max_right _ _))
    smallJets := small
    threshold := H
    logarithm_comparisons := fun i => complete _ (Or.inl ⟨i, rfl⟩)
    speed_comparisons := fun i => complete _ (Or.inr (Or.inl ⟨i, rfl⟩))
    gap_comparisons := fun i j ordered => complete _ (Or.inr (Or.inr (Or.inl ⟨i, j, ordered, rfl⟩)))
    speed_gap_comparisons := fun i j ordered => complete _ (Or.inr (Or.inr (Or.inr ⟨i, j, ordered, rfl⟩)))
    comparisons_diverge := by
      rintro i ⟨e, value⟩ mem
      have kind : RateGapExpression e := shape (e, value) mem
      rcases kind with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, l, ordered, rfl⟩ | ⟨j, l, ordered, rfl⟩
      · exact (T i).geometry.reference_diverges j
      · exact (T i).geometry.rate_diverges j
      · simpa only [RateExpression.eval, neg_one_mul, sub_eq_add_neg] using (T i).geometry.gap_diverges j l ordered
      · simpa only [RateExpression.eval, neg_one_mul, sub_eq_add_neg] using
          angularGeometry_speedGap_diverges (T i).geometry ordered
    ordinary_jet_bound := fun i j a ha u _ _ => by
      rw [referenceT]
      exact (O.jet_le_total i j ha u).trans (le_max_left _ _)
    positive_jet_small := fun L i j a positive ha u _ past window => by
      rw [referenceT]
      exact smallBound L i j a positive ha u past window
    backgroundControl := B
    background_domain := fun i sign j l z hit => ((background i sign j l).2.2 z hit.1).1
    background_value := fun i sign j l z hz => ((background i sign j l).2.2 z hz).2
    background_reference := fun i sign j l u => (background i sign j l).2.1 u
    background_bound := fun i sign j l => (background i sign j l).1.trans
      ((le_max_left _ _).trans (le_max_right _ _))
    geometry_bound := fun i => (geometry i).1.trans ((le_max_right _ _).trans (le_max_right _ _))
    geometry_error := error
    geometry_error_bound := fun i => (geometry i).2.2.2
    individual_return := fun V openV germ i => by
      obtain ⟨u₀, back⟩ := O.returns i V openV germ
      exact ⟨u₀, fun u later => by rw [referenceT]; exact back u later⟩
    ordinary_room_growth := OrdinaryRoomGrowth.of_deriv_bound T H buffer (fun i => (geometry i).2.2.1)
      O.bound (fun i _ _ z hz _ _ => derivative i z ((T i).room_ordinary_range hz).1)
    ordinary_room_drift := OrdinaryRoomDrift.of_strip_deriv T O.bound strip roomWidth
      (fun i z hz _ _ => derivative i z hz)
    ordinary_derivative_taylor := OrdinaryDerivativeTaylor.of_derivativeDisks _ _ R.taylorOrder
      (by have := O.width_positive; positivity) O.bound_positive.le
      (fun i sign j u v hit t ht w hw => disks i sign j u v hit t ht w hw) }
  exact ⟨A, rfl, rfl, O.taylorControl A R.taylorOrder ordinary slow width, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Packet tests over strip tests form a controlled family with Taylor control, once their paths, rooms and
backgrounds are controlled. Source: `04-calculus.tex:46–77,705–711,747–786`. -/
theorem exists_stripFamily (O : StripTests n b ι) (T : ι → PacketTest F n b R)
    (ordinary : ∀ i, (T i).ordinary = O.test R.jetOrder i)
    (slow : O.SlowAbout (fun i => (T i).path.anchor) (fun i => (T i).workingAnchor - R.backstep))
    (width : ∀ i sign j z, z ∈ ((T i).geometry.room sign j).domain → |z.im| < O.width / 2)
    (H : RateThreshold m) (shape : ∀ e ∈ H.comparisons, RateGapExpression e.1)
    (complete : ∀ e, RateGapExpression e → ∃ t ∈ H.comparisons, t.1 = e)
    {anchorFloor : ℝ} (floor : ∀ i, -anchorFloor ≤ (T i).path.anchor)
    (rules : ∀ i, FollowsFreeRules (T i).path) (cap : FamilyCapControl T)
    {constant bound : ℝ} (boundPositive : 0 < bound) {power buffer : ℕ} (error : VanishingModulus)
    (geometry : ∀ i, (T i).geometry.constant ≤ constant ∧ (T i).geometry.polylogPower ≤ power ∧
      (T i).geometry.bufferPower ≤ buffer ∧ ∀ u, (T i).workingAnchor - R.backstep ≤ u →
        (T i).geometry.error.value u ≤ error.value u)
    (B : ι → Bool → Fin m → Fin m → ControlledBackground R.taylorOrder)
    (background : ∀ i sign j l, (B i sign j l).constant ≤ bound ∧
      (∀ u, (B i sign j l).reference u = ((T i).path.referenceBackground u l : ℂ)) ∧
      ∀ z ∈ ((T i).geometry.room sign j).domain, z ∈ (B i sign j l).domain ∧
        (B i sign j l).value z = ((T i).geometry.determination sign j).background z l) :
    ∃ A : ControlledPacketTests F b R ι, A.test = T ∧ A.threshold = H ∧
      Nonempty (OrdinaryTaylorControl A R.taylorOrder) := by
  choose small near using fun L : ℝ => slow.window R.jetOrder L
  obtain ⟨A, tests, threshold, taylor, -⟩ := exists_stripFamily_bounds O T ordinary slow width H shape complete floor
    rules cap boundPositive error geometry B background small near
  exact ⟨A, tests, threshold, taylor⟩

#print axioms StripTests.taylorControl
#print axioms capControl_of_free
#print axioms exists_stripFamily_bounds
#print axioms exists_stripFamily

end Hilbert16.CleanRoom
