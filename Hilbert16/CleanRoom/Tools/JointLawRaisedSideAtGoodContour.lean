import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.ZeroTargets
import Hilbert16.FlagContours.Band
import Hilbert16.FlagContours.Trig
import Hilbert16.Separation.InnerBarrierAngle
/-! # The raised-weight barrier at the retained good contour -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Hilbert16.Blueprint Hilbert16.FlagContours
open scoped BigOperators Topology

variable {m n k : ℕ} {F : FlagSignature m k} {P : FreePath F} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- At the retained good contour, the exact own cosine beats the later
scales and the polynomial margin at the raised side weight.
Source: 02-flags.tex:581–630; 03-separation.tex:91–112,142–147. -/
theorem raisedSide_good_barrier_lower_at_power (G : AngularGeometry P) (sign : Bool) (j : Fin m)
    (u w K : ℝ) (powerLower : 2 ≤ K) (past : (G.room sign j).start < u) (weight : 0 ≤ w)
    (small : G.error.value u ≤ 1 / 2) (large : 4 ≤ P.referenceLog j u)
    (laterBudget : w * m * G.error.value u ≤ G.epsilon j / 8)
    (marginBudget : 32 * Real.exp 1 * P.rate j u ≤ G.epsilon j * (P.referenceLog j u) ^ 2) :
    G.epsilon j / 4 * P.joinCost j u ≤
      ((G.determination sign j).barrier j w K (atHeight sign u ((G.room sign j).good u))).re := by
  let B := G.room sign j
  let z := atHeight sign u (B.good u)
  let L := G.determination sign j
  let f := P.referenceLog j u
  let speed := P.rate j u
  let err := G.error.value u
  let epsilon := G.epsilon j
  let cost := Real.exp f / speed
  have speedPos : 0 < speed := G.rates_positive sign j u past
  have costPos : 0 < cost := by dsimp [cost]; positivity
  have epsilonPos : 0 < epsilon := G.epsilon_positive j
  have hz : z.re = u := atHeight_re sign u (B.good u)
  have ht : signedHeight sign z = B.good u := signedHeight_atHeight sign u (B.good u)
  have collar : z ∈ B.collar := by
    have width := B.collar_positive u past
    obtain ⟨lower, middle, upper⟩ := B.ordered u past
    refine ⟨⟨hz.symm ▸ past, ?_, ?_⟩, ?_⟩ <;> rw [ht, hz]
    · linarith
    · linarith [B.side_positive u past]
    · simpa only [sub_self, abs_zero] using width
  have closeness : |(L.logarithm j z).re - f| ≤ err := by
    simpa only [hz] using G.angular_real sign j j z le_rfl collar.1
  have lowerLog : f - err ≤ (L.logarithm j z).re := by linarith [(abs_le.mp closeness).1]
  have upperLog : (L.logarithm j z).re ≤ f + err := by linarith [(abs_le.mp closeness).2]
  have lowerExp : Real.exp f / 2 ≤ Real.exp (L.logarithm j z).re := by
    have lowerErr : (1 / 2 : ℝ) ≤ Real.exp (-err) := by linarith [Real.add_one_le_exp (-err)]
    calc
      _ = Real.exp f * (1 / 2) := by ring
      _ ≤ Real.exp f * Real.exp (-err) := mul_le_mul_of_nonneg_left lowerErr (Real.exp_pos _).le
      _ = Real.exp (f - err) := by rw [sub_eq_add_neg, Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr lowerLog
  have own : epsilon / 2 * cost ≤ (L.scale j z).re := by
    have cosine : Real.cos (L.logarithm j z).im = epsilon / speed := G.good_equation sign j u past
    rw [BandDetermination.scale, Complex.exp_re, cosine]
    calc
      _ = (Real.exp f / 2) * (epsilon / speed) := by dsimp [cost]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right lowerExp (div_nonneg epsilonPos.le speedPos.le)
  have sum : w * ∑ l ∈ Finset.univ.filter (j < ·), (L.scale l z).re ≤ epsilon / 8 * cost := by
    rw [Finset.mul_sum]
    have card : ((Finset.univ.filter (j < ·)).card : ℝ) ≤ m := by
      have h := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (j < ·)
      rw [Finset.card_univ, Fintype.card_fin] at h
      exact_mod_cast h
    calc
      _ ≤ ∑ _l ∈ Finset.univ.filter (j < ·), w * (err * cost) := by
        apply Finset.sum_le_sum
        intro l present
        have bounded := G.later_join_cost sign j l z (Finset.mem_filter.mp present).2 collar
        apply mul_le_mul_of_nonneg_left _ weight
        exact (le_abs_self _).trans (by simpa only [hz, FreePath.joinCost, FreePath.scale] using bounded)
      _ = (w * ((Finset.univ.filter (j < ·)).card : ℝ) * err) * cost := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ epsilon / 8 * cost := by
        apply mul_le_mul_of_nonneg_right _ costPos.le
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left card weight) (G.error.nonnegative u)).trans
          laterBudget
  let value := L.logarithm j z
  have halfLog : f / 2 ≤ value.re := by linarith
  have realPositive : 0 < value.re := by linarith
  have ne : value ≠ 0 := by
    intro zero
    rw [zero, Complex.zero_re] at realPositive
    exact lt_irrefl _ realPositive
  have halfNorm : f / 2 ≤ ‖value‖ := halfLog.trans (Complex.re_le_norm _)
  have expUpper : Real.exp value.re ≤ Real.exp f * Real.exp 1 := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have inverse : ‖value‖ ^ (-K) ≤ 4 / f ^ 2 := by
    calc
      _ ≤ ‖value‖ ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [powerLower])
      _ = 1 / ‖value‖ ^ 2 := by rw [Real.rpow_neg (norm_nonneg _), one_div]; norm_cast
      _ ≤ 1 / (f / 2) ^ 2 := by
        exact div_le_div_of_nonneg_left zero_le_one (pow_pos (by linarith) _) (pow_le_pow_left₀ (by linarith) halfNorm _)
      _ = 4 / f ^ 2 := by ring
  have margin : (L.scale j z / Complex.exp ((K : ℂ) * Complex.log value)).re ≤ epsilon / 8 * cost := by
    apply (Complex.re_le_norm _).trans
    change ‖Complex.exp value / Complex.exp ((K : ℂ) * Complex.log value)‖ ≤ _
    rw [norm_exp_div_cpowK value K ne]
    have budget : (4 * Real.exp 1) / f ^ 2 ≤ (epsilon / 8) / speed := by
      apply (div_le_div_iff₀ (pow_pos (by linarith) _) speedPos).mpr
      linarith only [marginBudget]
    calc
      _ ≤ (Real.exp f * Real.exp 1) * (4 / f ^ 2) :=
        mul_le_mul expUpper inverse (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
      _ = Real.exp f * ((4 * Real.exp 1) / f ^ 2) := by ring
      _ ≤ Real.exp f * ((epsilon / 8) / speed) := mul_le_mul_of_nonneg_left budget (Real.exp_pos _).le
      _ = epsilon / 8 * cost := by dsimp [cost]; ring
  change epsilon / 4 * cost ≤ (L.barrier j w K z).re
  rw [barrier_re]
  linarith only [own, sum, margin]

/-- The good contour estimate at the earlier band's prescribed power. -/
theorem raisedSide_good_barrier_lower (G : AngularGeometry P) (sign : Bool) (j : Fin m)
    (u w : ℝ) (past : (G.room sign j).start < u) (weight : 0 ≤ w)
    (small : G.error.value u ≤ 1 / 2) (large : 4 ≤ P.referenceLog j u)
    (laterBudget : w * m * G.error.value u ≤ G.epsilon j / 8)
    (marginBudget : 32 * Real.exp 1 * P.rate j u ≤ G.epsilon j * (P.referenceLog j u) ^ 2) :
    G.epsilon j / 4 * P.joinCost j u ≤
      ((G.determination sign j).barrier j w G.sidePower (atHeight sign u ((G.room sign j).good u))).re :=
  raisedSide_good_barrier_lower_at_power G sign j u w G.sidePower G.sidePower_lower
    past weight small large laterBudget marginBudget

/-- One logarithm threshold and one error floor give positivity at all
retained good contours of the chosen family at the larger side weight.
Source: 02-flags.tex:581–630; 03-separation.tex:91–112,142–147. -/
theorem raisedSide_good_threshold_payments (A : ControlledPacketTests F b R ι) {w eps : ℝ}
    (weight : 0 ≤ w) (positive : 0 < eps) (angles : ∀ i j, eps ≤ (A.test i).geometry.epsilon j) :
    ∃ start : ℝ, ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign j u, start ≤ u → ((A.test i).geometry.room sign j).start < u → H.Ready (A.test i).path u →
        4 ≤ (A.test i).path.referenceLog j u ∧ (A.test i).geometry.error.value u ≤ 1 / 2 ∧
        w * m * (A.test i).geometry.error.value u ≤ (A.test i).geometry.epsilon j / 8 ∧
        32 * Real.exp 1 * (A.test i).path.rate j u ≤ (A.test i).geometry.epsilon j * (A.test i).path.referenceLog j u ^ 2 := by
  let c := w * (m : ℝ)
  have cNonnegative : 0 ≤ c := by dsimp [c]; positivity
  have cPositive : 0 < c + 1 := by linarith
  let cap := min (1 / 2) (eps / (8 * (c + 1)))
  have capPositive : 0 < cap := lt_min (by norm_num) (by positivity)
  obtain ⟨start, errors⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds capPositive))
  let M := 32 * Real.exp 1 * A.commonBound / eps
  obtain ⟨floor, polynomial⟩ := eventually_atTop.mp
    (Hilbert16.Separation.eventually_mul_one_add_pow_le_exp M A.polylogBound)
  let H : RateThreshold m := ⟨List.ofFn (fun j => (.logarithm j, max 4 (Real.exp floor)))⟩
  refine ⟨start, H, ?_, ?_⟩
  · intro e he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    obtain ⟨q, hq, name⟩ := A.logarithm_comparisons j
    exact ⟨q, hq, name.symm⟩
  · intro i sign j u late past ready
    let T := A.test i
    let G := T.geometry
    let f := T.path.referenceLog j u
    have shape : max 4 (Real.exp floor) ≤ f :=
      ready (.logarithm j, max 4 (Real.exp floor)) (List.mem_ofFn.mpr ⟨j, rfl⟩)
    have large : 4 ≤ f := (le_max_left _ _).trans shape
    have fPositive : 0 < f := by linarith
    have floorLog : floor ≤ Real.log f := Real.le_log_iff_exp_le fPositive |>.mpr ((le_max_right _ _).trans shape)
    have polyBound : M * (1 + Real.log f) ^ A.polylogBound ≤ f := by
      simpa only [Real.exp_log fPositive] using polynomial (Real.log f) floorLog
    have after : T.workingAnchor - R.backstep ≤ u := by
      rw [← T.geometry_backstep, ← G.common_start sign j]
      exact past.le
    have strict := errors u late
    have capErr : G.error.value u ≤ cap := (A.geometry_error_bound i u after).trans strict.le
    have paid : c * G.error.value u ≤ eps / 8 := by
      apply le_trans (mul_le_mul_of_nonneg_right (show c ≤ c + 1 by linarith) (G.error.nonnegative u))
      have h := (le_div_iff₀ (show (0 : ℝ) < 8 * (c + 1) by positivity)).mp
        (capErr.trans (min_le_right _ _))
      linarith only [h]
    have logBase : 1 ≤ 1 + Real.log f := by linarith [Real.log_nonneg (by linarith : 1 ≤ f)]
    have rate : T.path.rate j u ≤ A.commonBound * f * (1 + Real.log f) ^ A.polylogBound := by
      apply ((G.real_rate_bounds sign j j u past).2).trans
      exact mul_le_mul (mul_le_mul_of_nonneg_right (A.geometry_bound i) fPositive.le)
        (pow_le_pow_right₀ logBase (A.polylog_bound i)) (pow_nonneg (zero_le_one.trans logBase) _)
        (mul_nonneg A.commonBound_positive.le fPositive.le)
    have budget : 32 * Real.exp 1 * T.path.rate j u ≤ G.epsilon j * f ^ 2 := by
      have h : 32 * Real.exp 1 * A.commonBound * (1 + Real.log f) ^ A.polylogBound ≤ f * eps := by
        apply (div_le_iff₀ positive).mp
        rw [← div_mul_eq_mul_div]
        exact polyBound
      calc
        _ ≤ (32 * Real.exp 1) * (A.commonBound * f * (1 + Real.log f) ^ A.polylogBound) := by gcongr
        _ = (32 * Real.exp 1 * A.commonBound * (1 + Real.log f) ^ A.polylogBound) * f := by ring
        _ ≤ (f * eps) * f := mul_le_mul_of_nonneg_right h fPositive.le
        _ = eps * f ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (angles i j) (sq_nonneg f)
    exact ⟨large, capErr.trans (min_le_left _ _),
      paid.trans (div_le_div_of_nonneg_right (angles i j) (by norm_num)), budget⟩

/-- The selected common thresholds give the original good contour bound. -/
theorem raisedSide_good_threshold_lower (A : ControlledPacketTests F b R ι) {w eps : ℝ}
    (weight : 0 ≤ w) (positive : 0 < eps) (angles : ∀ i j, eps ≤ (A.test i).geometry.epsilon j) :
    ∃ start : ℝ, ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign j u, start ≤ u → ((A.test i).geometry.room sign j).start < u → H.Ready (A.test i).path u →
        (A.test i).geometry.epsilon j / 4 * (A.test i).path.joinCost j u ≤
        (((A.test i).geometry.determination sign j).barrier j w (A.test i).geometry.sidePower
          (atHeight sign u (((A.test i).geometry.room sign j).good u))).re := by
  obtain ⟨start, H, names, payments⟩ := raisedSide_good_threshold_payments A weight positive angles
  refine ⟨start, H, names, fun i sign j u late past ready => ?_⟩
  obtain ⟨large, small, later, correction⟩ := payments i sign j u late past ready
  exact raisedSide_good_barrier_lower (A.test i).geometry sign j u w past weight small large later correction

/-- At the common margin cutoff, every retained good contour lies on
the positive side of the raised barrier. -/
theorem raisedSide_good_threshold (A : ControlledPacketTests F b R ι) {w eps : ℝ}
    (weight : 0 ≤ w) (positive : 0 < eps) (angles : ∀ i j, eps ≤ (A.test i).geometry.epsilon j) :
    ∃ start : ℝ, ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign j u, start ≤ u → ((A.test i).geometry.room sign j).start < u → H.Ready (A.test i).path u →
        0 < (((A.test i).geometry.determination sign j).barrier j w (A.test i).geometry.sidePower
          (atHeight sign u (((A.test i).geometry.room sign j).good u))).re := by
  obtain ⟨start, H, names, bounds⟩ := raisedSide_good_threshold_lower A weight positive angles
  refine ⟨start, H, names, fun i sign j u late past ready => ?_⟩
  have cost : 0 < (A.test i).path.joinCost j u := div_pos (Real.exp_pos _) ((A.test i).geometry.rates_positive sign j u past)
  exact (mul_pos (div_pos ((A.test i).geometry.epsilon_positive j) (by norm_num)) cost).trans_le
    (bounds i sign j u late past ready)

#print axioms raisedSide_good_barrier_lower_at_power
#print axioms raisedSide_good_barrier_lower
#print axioms raisedSide_good_threshold_payments
#print axioms raisedSide_good_threshold_lower
#print axioms raisedSide_good_threshold

end Hilbert16.CleanRoom.JointGrowth
