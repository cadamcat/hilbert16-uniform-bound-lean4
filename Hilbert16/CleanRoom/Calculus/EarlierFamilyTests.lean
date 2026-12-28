import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorAnalytic
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.EarlierAnchor
import Hilbert16.CleanRoom.Calculus.ExactAnchors
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Tools.JointLawClockFreeComparisonReadback
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
/-! # A controlled family read about earlier anchors with its own ordinary tests

A member of a controlled family is read about the anchor `min (path anchor) (cut + s)`: the same free logarithms,
references and rooms, about an anchor at most the backstep earlier (`earlierPath`, `earlierGeometry`), with its own
ordinary tests, backgrounds, jets and Taylor controls, and the working anchor `cut + s`. The cut is the same. The
geometric constant grows by `earlierFactor` of the backstep. The threshold keeps the rate and gap comparisons of the
family, which do not read the anchor. The raw growth of the ordinary derivative on the rooms holds without a
threshold: the rooms have a common height, where the differentiated Taylor comparison bounds the derivative, and the
real part of the scale is bounded below on the rooms.
Source: `02-flags.tex:288–336,602–630,793–805`; `04-calculus.tex:36–62,110–127`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

theorem earlierFactor_pos {D : ℝ} (h : 0 ≤ D) : 0 < earlierFactor D := by
  unfold earlierFactor
  exact mul_pos (Real.exp_pos _) (by linarith)

theorem one_le_earlierFactor {D : ℝ} (h : 0 ≤ D) : 1 ≤ earlierFactor D := by
  unfold earlierFactor
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp h) (by linarith)

/-- The rooms of a controlled family lie within the square of its common bound of the real axis. -/
theorem room_im_le_commonBound_sq (A : ControlledPacketTests F b R ι) (i : ι) (sign : Bool) (j : Fin m)
    {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).domain) : |z.im| ≤ A.commonBound * A.commonBound := by
  let G := (A.test i).geometry
  have constant := A.geometry_bound i
  have cPositive := G.constant_positive
  have low := (G.real_rate_bounds sign j j z.re hz.1).1
  have one := G.reference_positive sign j j z.re hz.1
  have ratePositive := G.rates_positive sign j z.re hz.1
  have floor : 1 / G.constant ≤ (A.test i).path.rate j z.re :=
    (div_le_div_of_nonneg_right one.le cPositive.le).trans low
  have height : G.constant / (A.test i).path.rate j z.re ≤ G.constant * G.constant := by
    rw [div_le_iff₀ ratePositive]
    rw [div_le_iff₀ cPositive] at floor
    nlinarith
  have square : G.constant * G.constant ≤ A.commonBound * A.commonBound :=
    mul_le_mul constant constant cPositive.le (cPositive.le.trans constant)
  exact (G.angular_width sign j z hz).trans (height.trans square)

/-- On rooms of height at most `h`, the first differentiated comparison bounds the complex derivative of the
ordinary tests by the comparison constant times `h + 1`. -/
theorem derivTaylor_height_bound {test : ι → PacketTest F n b R} {M : ℕ}
    (H : OrdinaryDerivativeTaylor (fun i => (test i).ordinary)
      (fun i sign j => ((test i).geometry.room sign j).domain) M) {h : ℝ}
    (height : ∀ i sign j (z : ℂ), z ∈ ((test i).geometry.room sign j).domain → |z.im| ≤ h) :
    ∃ D : ℝ, ∀ i sign j (z : ℂ), z ∈ ((test i).geometry.room sign j).domain →
      ‖deriv (test i).ordinary.value z‖ ≤ D := by
  obtain ⟨K, nonneg, bounds⟩ := H
  refine ⟨K * |h| + K, fun i sign band z inside => ?_⟩
  have inDomain : z ∈ (test i).ordinary.domain := ((test i).room_ordinary_range inside).1
  have hdiff : DifferentiableAt ℂ (test i).ordinary.value z :=
    ((test i).ordinary.holomorphic z inDomain).differentiableAt
  rw [deriv_pi fun j => differentiableAt_pi.mp hdiff j]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  let f := fun w => (test i).ordinary.value w j
  let g := fun x : ℝ => ((test i).ordinary.real_reference x j : ℂ)
  have zEq : z = (z.re : ℂ) + Complex.I * z.im := by rw [mul_comm Complex.I, Complex.re_add_im]
  have analytic : AnalyticOnNhd ℂ f (test i).ordinary.domain :=
    fun w hw => ((ContinuousLinearMap.proj j : ComplexSpace n →L[ℂ] ℂ).analyticAt _).comp
      ((test i).ordinary.holomorphic w hw)
  have inside' : (z.re : ℂ) + Complex.I * z.im ∈ ((test i).geometry.room sign band).domain := by
    rw [← zEq]
    exact inside
  have inDomain' : (z.re : ℂ) + Complex.I * z.im ∈ (test i).ordinary.domain := by
    rw [← zEq]
    exact inDomain
  have vertical := realJet_verticalLine (test i).ordinary.domain_open analytic z.re z.im 1 inDomain'
  have polynomial : realJet 1 (realTaylor 1 g z.re) z.im = Complex.I * realJet 1 g z.re := by
    rw [Hilbert16.OneRateLayers.PathSupply.realJet_realTaylor]
    simp
  obtain ⟨jets, comparison⟩ := bounds i sign band j z.re z.im inside'
  have error := comparison 1 1 (le_max_left _ _) le_rfl le_rfl
  change ‖realJet 1 (fun y => f ((z.re : ℂ) + Complex.I * y)) z.im -
    realJet 1 (realTaylor 1 g z.re) z.im‖ ≤ _ at error
  rw [vertical, polynomial, pow_one, iteratedDeriv_one, show (1 + 1 - 1 : ℕ) = 1 by decide, pow_one, ← zEq] at error
  have hz : |z.im| ≤ |h| := (height i sign band z inside).trans (le_abs_self h)
  calc ‖deriv f z‖ = ‖Complex.I * deriv f z‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ ‖Complex.I * deriv f z - Complex.I * realJet 1 g z.re‖ + ‖Complex.I * realJet 1 g z.re‖ := by
      simpa only [sub_add_cancel] using
        norm_add_le (Complex.I * deriv f z - Complex.I * realJet 1 g z.re) (Complex.I * realJet 1 g z.re)
    _ ≤ K * |h| + K := by
      rw [norm_mul, Complex.norm_I, one_mul]
      exact add_le_add (error.trans (mul_le_mul_of_nonneg_left hz nonneg)) (jets 1 le_rfl (le_max_left _ _))

private theorem entering_nonneg (P : FreePath F) (j : Fin m) : 0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with h
  · unfold FreePath.exceptional
    split
    · norm_num
    · next x hx =>
      exact Real.log_nonneg (by linarith [P.uncapped_positive _ x hx])
  · exact le_refl 0

/-- Room growth from one derivative bound, at any threshold: the real part of each room's own scale is at least
`1 / (2 ^ p * p!)` on the room (the buffer exponent is at most `p`), and the logarithm of the derivative is at most a
multiple of that scale plus the entering cost. Source: `04-calculus.tex:46–62`; `02-flags.tex:602–630`. -/
theorem ordinaryRoomGrowth_of_derivBound {test : ι → PacketTest F n b R} (threshold : RateThreshold m) (p : ℕ)
    (hp : ∀ i, (test i).geometry.bufferPower ≤ p) (D : ℝ)
    (hD : ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ ((test i).geometry.room sign j).domain → ‖deriv (test i).ordinary.value z‖ ≤ D) :
    OrdinaryRoomGrowth test threshold := by
  have hc0 : (0 : ℝ) < 1 / (2 ^ p * (p.factorial : ℝ)) := by positivity
  set c : ℝ := 1 / (2 ^ p * (p.factorial : ℝ)) with hc
  have hscale : ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ ((test i).geometry.room sign j).domain →
        c ≤ (((test i).geometry.determination sign j).scale j z).re := by
    intro i sign j z hz
    have hstart : ((test i).geometry.room sign j).start < z.re := hz.1
    have hL : 1 < (test i).path.referenceLog j z.re :=
      (test i).geometry.reference_positive sign j j z.re hstart
    have hbuf := (test i).geometry.retained_buffer sign j j z le_rfl hz
    set L := (test i).path.referenceLog j z.re with hLdef
    have hq : (1 + L) ^ (test i).geometry.bufferPower ≤ 2 ^ p * (p.factorial : ℝ) * Real.exp L := by
      have h1 : (1 + L) ^ (test i).geometry.bufferPower ≤ (1 + L) ^ p :=
        pow_le_pow_right₀ (by linarith) (hp i)
      have h2 : (1 + L) ^ p ≤ (2 * L) ^ p := pow_le_pow_left₀ (by linarith) (by linarith) p
      have h3 : L ^ p / (p.factorial : ℝ) ≤ Real.exp L :=
        Real.pow_div_factorial_le_exp (x := L) (by linarith) p
      have h4 : L ^ p ≤ (p.factorial : ℝ) * Real.exp L := by
        rw [mul_comm]; exact (div_le_iff₀ (by positivity)).1 h3
      calc (1 + L) ^ (test i).geometry.bufferPower ≤ (1 + L) ^ p := h1
        _ ≤ (2 * L) ^ p := h2
        _ = 2 ^ p * L ^ p := mul_pow 2 L p
        _ ≤ 2 ^ p * ((p.factorial : ℝ) * Real.exp L) := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = 2 ^ p * (p.factorial : ℝ) * Real.exp L := by ring
    have hpos : 0 < (1 + L) ^ (test i).geometry.bufferPower := pow_pos (by linarith) _
    have hlow : c ≤ Real.exp L / (1 + L) ^ (test i).geometry.bufferPower := by
      rw [le_div_iff₀ hpos]
      calc c * (1 + L) ^ (test i).geometry.bufferPower
          ≤ c * (2 ^ p * (p.factorial : ℝ) * Real.exp L) := mul_le_mul_of_nonneg_left hq hc0.le
        _ = Real.exp L := by rw [hc]; field_simp
    exact hlow.trans hbuf
  unfold OrdinaryRoomGrowth
  refine ⟨Real.log (max 1 D) / c, ?_⟩
  intro i sign j z hz _ _
  have hdD := hD i sign j z hz
  have hmax1 : (1 : ℝ) ≤ max 1 ‖deriv (test i).ordinary.value z‖ := le_max_left _ _
  have hlog : Real.log (max 1 ‖deriv (test i).ordinary.value z‖) ≤ Real.log (max 1 D) :=
    Real.log_le_log (by linarith) (max_le_max le_rfl hdD)
  have hlogD : 0 ≤ Real.log (max 1 D) := Real.log_nonneg (le_max_left _ _)
  have hK : 0 ≤ Real.log (max 1 D) / c := div_nonneg hlogD hc0.le
  have hent := entering_nonneg (test i).path j
  have hsc := hscale i sign j z hz
  have hsplit : Real.log (max 1 D) = Real.log (max 1 D) / c * c := (div_mul_cancel₀ _ hc0.ne').symm
  calc Real.log (max 1 ‖deriv (test i).ordinary.value z‖) ≤ Real.log (max 1 D) := hlog
    _ = Real.log (max 1 D) / c * c := hsplit
    _ ≤ Real.log (max 1 D) / c *
        ((((test i).geometry.determination sign j).scale j z).re + (test i).path.enteringExceptional j) :=
      mul_le_mul_of_nonneg_left (by linarith) hK

/-- The anchor of a member about its cut moved by `s`: the path anchor, or the cut plus `s` when that is earlier. -/
def earlierAnchor (T : PacketTest F n b R) (s : ℝ) : ℝ := min T.path.anchor (T.workingAnchor - R.backstep + s)

theorem earlierAnchor_late (T : PacketTest F n b R) {s : ℝ} (positive : 0 < s) : T.path.start < earlierAnchor T s := by
  have := T.path_backstep
  exact lt_min T.path.anchor_after_start (by linarith)

theorem earlierAnchor_le (T : PacketTest F n b R) (s : ℝ) : earlierAnchor T s ≤ T.path.anchor := min_le_left _ _

theorem earlierAnchor_close (T : PacketTest F n b R) {s : ℝ} (positive : 0 < s) :
    T.path.anchor - earlierAnchor T s ≤ R.backstep := by
  have := T.working_anchor_after_tuning
  have := R.backstep_positive
  unfold earlierAnchor
  rcases min_choice T.path.anchor (T.workingAnchor - R.backstep + s) with h | h <;> rw [h] <;> linarith

theorem earlierAnchor_near (T : PacketTest F n b R) {s : ℝ} (positive : 0 < s) :
    |earlierAnchor T s - T.path.anchor| ≤ R.backstep := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (earlierAnchor_le T s))]
  exact earlierAnchor_close T positive

/-- A member read about the earlier anchor, with its own ordinary test, rooms and cut, at backstep `s`. -/
def testAtEarlier (T : PacketTest F n b R) {s : ℝ} (positive : 0 < s) :
    PacketTest F n b (JointGrowth.withBackstep R s positive) where
  path := earlierPath T.path (earlierAnchor_late T positive)
  ordinary := T.ordinary
  workingAnchor := T.workingAnchor - R.backstep + s
  working_anchor_after_tuning := min_le_right _ _
  geometry := earlierGeometry T.geometry (earlierAnchor_late T positive) (earlierAnchor_le T s)
    (earlierAnchor_close T positive)
  geometry_order := T.geometry_order
  side_weight_guard := T.side_weight_guard
  join_epsilon_guard := T.join_epsilon_guard
  full_ordinary_range sign j z hz _ := T.room_ordinary_range hz
  backstep_room := by
    change _ ≤ T.workingAnchor - R.backstep + s - s
    rw [add_sub_cancel_right]
    exact T.backstep_room
  path_backstep := by
    change _ ≤ T.workingAnchor - R.backstep + s - s
    rw [add_sub_cancel_right]
    exact T.path_backstep
  geometry_backstep := by
    change T.geometry.commonStart = T.workingAnchor - R.backstep + s - s
    rw [add_sub_cancel_right]
    exact T.geometry_backstep

theorem testAtEarlier_cut (T : PacketTest F n b R) {s : ℝ} (positive : 0 < s) :
    (testAtEarlier T positive).workingAnchor - (JointGrowth.withBackstep R s positive).backstep =
      T.workingAnchor - R.backstep :=
  add_sub_cancel_right _ _

theorem testAtEarlier_anchor (T : PacketTest F n b R) {s : ℝ} (positive : 0 < s) :
    (testAtEarlier T positive).path.anchor = earlierAnchor T s := rfl

theorem testAtEarlier_freeLog (T : PacketTest F n b R) {s : ℝ} (positive : 0 < s) :
    (testAtEarlier T positive).path.freeLog = T.path.freeLog := rfl

theorem testAtEarlier_referenceLog (T : PacketTest F n b R) {s : ℝ} (positive : 0 < s) :
    (testAtEarlier T positive).path.referenceLog = T.path.referenceLog := rfl

theorem testAtEarlier_ordinary (T : PacketTest F n b R) {s : ℝ} (positive : 0 < s) :
    (testAtEarlier T positive).ordinary = T.ordinary := rfl

/-- Readiness of a clock-free threshold passes between a member and the member read about the earlier anchor. -/
theorem testAtEarlier_ready_iff (T : PacketTest F n b R) {s : ℝ} (positive : 0 < s) {H : RateThreshold m}
    (free : H.ClockFree) (u : ℝ) : H.Ready (testAtEarlier T positive).path u ↔ H.Ready T.path u :=
  RateThreshold.ready_iff_of_clockFree (P := (testAtEarlier T positive).path) (Q := T.path) H free rfl u

/-- Ordinary Taylor data about anchors moved by at most `D` hold with the windows enlarged by `D`. -/
def taylorNearAnchors {N : ℕ} {ordinary : ι → OrdinaryTest n b N}
    {region : ι → Bool → Fin m → Set ℂ} {forward anchor anchor' : ι → ℝ} {M : ℕ} {D : ℝ}
    (T : OrdinaryTaylorControlData ordinary region forward anchor M) (near : ∀ i, |anchor' i - anchor i| ≤ D) :
    OrdinaryTaylorControlData ordinary region forward anchor' M where
  constant := T.constant
  constant_positive := T.constant_positive
  smallJets L := T.smallJets (L + D)
  real_jet_bound := T.real_jet_bound
  positive_jet_small L i j a pos ha u hu late window := T.positive_jet_small (L + D) i j a pos ha u hu late
    ((abs_sub_le u (anchor' i) (anchor i)).trans (add_le_add window (near i)))
  comparison := T.comparison

/-- A controlled family read about the earlier anchors, with its own ordinary tests, backgrounds and jets, at
backstep `s`. Its threshold is the family's rate and gap comparisons. -/
def testsAtEarlier (A : ControlledPacketTests F b R ι) (tuned : ∀ i, TunedFreeRules (A.test i).path)
    {s : ℝ} (positive : 0 < s) : ControlledPacketTests F b (JointGrowth.withBackstep R s positive) ι where
  test i := testAtEarlier (A.test i) positive
  ordinary_forward_strip i z past cut := A.ordinary_forward_strip i z past
    ((testAtEarlier_cut (A.test i) positive).symm.trans_le cut)
  ordinary_room_width := A.ordinary_room_width
  startFloor := A.startFloor
  start_floor i sign j pos :=
    (sub_le_sub_right (earlierAnchor_le (A.test i) s) _).trans (A.start_floor i sign j pos)
  anchorFloor := A.anchorFloor + R.backstep
  anchor_floor i := by
    have := A.anchor_floor i
    have := earlierAnchor_close (A.test i) positive
    change -(A.anchorFloor + R.backstep) ≤ earlierAnchor (A.test i) s
    linarith
  polylogBound := A.polylogBound
  polylog_bound := A.polylog_bound
  bufferBound := A.bufferBound
  buffer_bound := A.buffer_bound
  free_rules i := ((tuned i).earlier (earlierAnchor_late (A.test i) positive)).follows
  cap_control d e c next lt lead run ε small := by
    obtain ⟨U, hU⟩ := A.cap_control d e c next lt lead run ε small
    exact ⟨U, fun i u far cut => hU i u far ((testAtEarlier_cut (A.test i) positive).symm.trans_le cut)⟩
  commonBound := A.commonBound * earlierFactor R.backstep
  commonBound_positive := mul_pos A.commonBound_positive (earlierFactor_pos R.backstep_positive.le)
  smallJets L := A.smallJets (L + R.backstep)
  threshold := rateGapThreshold A
  logarithm_comparisons j := rateGapThreshold_complete A (Or.inl ⟨j, rfl⟩)
  speed_comparisons j := rateGapThreshold_complete A (Or.inr (Or.inl ⟨j, rfl⟩))
  gap_comparisons i j lt := rateGapThreshold_complete A (Or.inr (Or.inr (Or.inl ⟨i, j, lt, rfl⟩)))
  speed_gap_comparisons i j lt := rateGapThreshold_complete A (Or.inr (Or.inr (Or.inr ⟨i, j, lt, rfl⟩)))
  comparisons_diverge i e he := by
    obtain ⟨shape, held⟩ := rateGapThreshold_shape A he
    exact (A.comparisons_diverge i e held).congr fun u =>
      RateExpression.eval_eq_of_clockFree (P := (A.test i).path)
        (Q := (testAtEarlier (A.test i) positive).path) e.1 shape.clockFree rfl u
  ordinary_jet_bound i j a ha u hu cut := (A.ordinary_jet_bound i j a ha u hu
    ((testAtEarlier_cut (A.test i) positive).symm.trans_le cut)).trans
    (le_mul_of_one_le_right A.commonBound_positive.le (one_le_earlierFactor R.backstep_positive.le))
  positive_jet_small L i j a pos ha u hu cut window := A.positive_jet_small (L + R.backstep) i j a pos ha u hu
    ((testAtEarlier_cut (A.test i) positive).symm.trans_le cut)
    ((abs_sub_le u (earlierAnchor (A.test i) s) (A.test i).path.anchor).trans
      (add_le_add window (earlierAnchor_near (A.test i) positive)))
  backgroundControl i sign j l := A.backgroundControl i sign j l
  background_domain i sign j l z hz := A.background_domain i sign j l
    ⟨hz.1, (testAtEarlier_cut (A.test i) positive).symm.trans_le hz.2⟩
  background_value i sign j l := A.background_value i sign j l
  background_reference i sign j l u := A.background_reference i sign j l u
  background_bound i sign j l := (A.background_bound i sign j l).trans
    (le_mul_of_one_le_right A.commonBound_positive.le (one_le_earlierFactor R.backstep_positive.le))
  geometry_bound i := mul_le_mul_of_nonneg_right (A.geometry_bound i) (earlierFactor_pos R.backstep_positive.le).le
  geometry_error := A.geometry_error
  geometry_error_bound i u cut := A.geometry_error_bound i u
    ((testAtEarlier_cut (A.test i) positive).symm.trans_le cut)
  individual_return W hW hb i := A.individual_return W hW hb i
  ordinary_derivative_taylor := A.ordinary_derivative_taylor
  ordinary_room_growth := by
    obtain ⟨D, bound⟩ := derivTaylor_height_bound A.ordinary_derivative_taylor
      fun i sign j z hz => room_im_le_commonBound_sq A i sign j hz
    exact ordinaryRoomGrowth_of_derivBound (test := fun i => testAtEarlier (A.test i) positive) _ A.bufferBound
      A.buffer_bound D fun i sign j z hz => bound i sign j z hz
  ordinary_room_drift := let ⟨K, hK⟩ := A.ordinary_room_drift
    ⟨K, fun i sign j z hz cut => hK i sign j z hz ((testAtEarlier_cut (A.test i) positive).symm.trans_le cut)⟩

theorem testsAtEarlier_test (A : ControlledPacketTests F b R ι) (tuned : ∀ i, TunedFreeRules (A.test i).path)
    {s : ℝ} (positive : 0 < s) (i : ι) :
    (testsAtEarlier A tuned positive).test i = testAtEarlier (A.test i) positive := rfl

theorem testsAtEarlier_threshold (A : ControlledPacketTests F b R ι) (tuned : ∀ i, TunedFreeRules (A.test i).path)
    {s : ℝ} (positive : 0 < s) : (testsAtEarlier A tuned positive).threshold = rateGapThreshold A := rfl

/-- The Taylor control of the ordinary tests is kept, with windows about the earlier anchors enlarged by the backstep. -/
theorem testsAtEarlier_taylor (A : ControlledPacketTests F b R ι) (tuned : ∀ i, TunedFreeRules (A.test i).path)
    {s : ℝ} (positive : 0 < s) {M : ℕ} (T : Nonempty (OrdinaryTaylorControl A M)) :
    Nonempty (OrdinaryTaylorControl (testsAtEarlier A tuned positive) M) := by
  obtain ⟨T⟩ := T
  exact ⟨taylorNearAnchors (OrdinaryTaylorControlData.mono T fun i => (testAtEarlier_cut (A.test i) positive).ge)
    fun i => earlierAnchor_near (A.test i) positive⟩

#print axioms testsAtEarlier
#print axioms testsAtEarlier_taylor

end Hilbert16.CleanRoom.JointGrowth
