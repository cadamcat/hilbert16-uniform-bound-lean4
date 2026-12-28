import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveA.Pending.PrincipalLog
import Hilbert16.AdditiveB.ChargeBaseFlow
import Hilbert16.AdditiveB.ChargeCoreFraction
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.AdditiveB.ComplexPassage
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualInnerDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveExtendedPolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalBox
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowWorkingPoint
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # The inner point is a working point of the formal library -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom InnerValid chargeArguments)
open scoped BigOperators

/-- The padding of a lateral geometry is at most its tilt. At the real point `q₀` the radial room gives a ball of
radius `padding · q₀` inside the polygon; the point `q₀ ∓ i · tilt · q₀` lies in that ball and violates the obstacle
inequality unless `padding ≤ tilt`. -/
private lemma workPadding_le (G : AdditiveLateralGeometry) (upper : Bool) {q₀ R₀ : ℝ}
    (hq : G.threshold < q₀) (h4 : 4 * q₀ < R₀) : G.padding ≤ G.tilt := by
  by_contra hcon
  push_neg at hcon
  have hq0 : 0 < q₀ := by linarith [G.threshold_large]
  have hmem : q₀ ∈ Set.Icc q₀ R₀ := ⟨le_rfl, by linarith⟩
  obtain ⟨-, hball⟩ := G.radial_room upper q₀ R₀ q₀ hq h4 hmem
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = if upper then -(G.tilt * q₀) else G.tilt * q₀ := ⟨_, rfl⟩
  have hp : 0 < G.tilt * q₀ := mul_pos G.tilt_positive hq0
  have hvabs : |v| = G.tilt * q₀ := by
    rw [hv]
    cases upper
    · show |G.tilt * q₀| = G.tilt * q₀
      exact abs_of_pos hp
    · show |-(G.tilt * q₀)| = G.tilt * q₀
      rw [abs_neg, abs_of_pos hp]
  have hw : (⟨q₀, v⟩ : ℂ) ∈ Metric.ball ((q₀ : ℝ) : ℂ) (G.padding * |q₀|) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 := Complex.norm_le_abs_re_add_abs_im ((⟨q₀, v⟩ : ℂ) - ((q₀ : ℝ) : ℂ))
    have h3 : ((⟨q₀, v⟩ : ℂ) - ((q₀ : ℝ) : ℂ)).re = 0 := by simp
    have h5 : ((⟨q₀, v⟩ : ℂ) - ((q₀ : ℝ) : ℂ)).im = v := by simp
    rw [h3, h5, abs_zero, zero_add, hvabs] at h1
    rw [abs_of_pos hq0]
    exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_right hcon hq0)
  have hpoly : (⟨q₀, v⟩ : ℂ) ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q₀ R₀ upper :=
    hball hw
  obtain ⟨-, -, -, hob⟩ := hpoly
  have hob' : G.obstacle * q₀ - G.tilt * |q₀| < (if upper then v else -v) := hob
  have hs : (if upper then v else -v) = -(G.tilt * q₀) := by
    rw [hv]
    cases upper <;> simp
  rw [hs, abs_of_pos hq0] at hob'
  nlinarith [mul_pos G.obstacle_positive hq0]

/-- Lower bound for the obstacle margin at an inner clock `q` with `Re q > 0`. The sign-adjusted imaginary part is
either nonnegative, or its modulus is below `α₀ Re q`; in both cases the margin is at least `5/8 · tilt · ‖q‖`. -/
private lemma workObstacle_lower (G : AdditiveLateralGeometry) (upper : Bool) {α₀ q₀ : ℝ} {q : ℂ}
    (hq₀ : 0 < q₀) (hq₀q : q₀ ≤ ‖q‖) (hre : 0 < q.re) (hα₀ : 0 < α₀) (hαt : α₀ ≤ G.tilt / 64)
    (hyq : -(α₀ * q.re) < (if upper then q.im else -q.im)) :
    5 / 8 * G.tilt * ‖q‖ ≤ (if upper then q.im else -q.im) + G.tilt * q.re - G.obstacle * q₀ := by
  have ht := G.tilt_positive
  have ht1 := G.tilt_small
  have hob : G.obstacle * q₀ ≤ G.tilt / 4 * ‖q‖ := by
    have h1 : G.obstacle * q₀ ≤ G.tilt / 4 * q₀ :=
      mul_le_mul_of_nonneg_right G.obstacle_small.le hq₀.le
    have h2 : G.tilt / 4 * q₀ ≤ G.tilt / 4 * ‖q‖ :=
      mul_le_mul_of_nonneg_left hq₀q (by linarith)
    linarith
  have hnorm : ‖q‖ ≤ q.re + |q.im| := by
    have h := Complex.norm_le_abs_re_add_abs_im q
    rwa [abs_of_pos hre] at h
  have hsame : |q.im| = |if upper then q.im else -q.im| := by
    cases upper <;> simp
  rcases le_or_gt 0 (if upper then q.im else -q.im) with hu0 | hu0
  · rw [abs_of_nonneg hu0] at hsame
    have h1 : G.tilt * ‖q‖ ≤ G.tilt * (q.re + (if upper then q.im else -q.im)) :=
      mul_le_mul_of_nonneg_left (by linarith) ht.le
    have h2 : G.tilt * (if upper then q.im else -q.im) ≤ (if upper then q.im else -q.im) :=
      mul_le_of_le_one_left hu0 (by linarith)
    nlinarith [mul_nonneg ht.le (norm_nonneg q)]
  · rw [abs_of_neg hu0] at hsame
    have hnq : ‖q‖ < (1 + α₀) * q.re := by nlinarith
    have hk1 : 7 / 8 * G.tilt * ‖q‖ ≤ 7 / 8 * G.tilt * ((1 + α₀) * q.re) :=
      mul_le_mul_of_nonneg_left hnq.le (by linarith)
    have hc : 0 ≤ G.tilt - α₀ - 7 / 8 * G.tilt * (1 + α₀) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hαt) (by linarith : (0:ℝ) ≤ 1 + 7 / 8 * G.tilt),
        mul_nonneg ht.le (sub_nonneg.2 ht1.le)]
    have hk2 : 7 / 8 * G.tilt * ((1 + α₀) * q.re) ≤ (G.tilt - α₀) * q.re := by
      nlinarith [mul_nonneg hc hre.le]
    linarith

/-- The ball of radius `padding/2 · ‖q‖` about an inner clock `q` lies in the polygon of the real point `q₀` and the
outer modulus `R₀`. The obstacle margin at `q` is at least `(1 + tilt)` times that radius, and the margin changes by at
most `(1 + tilt)` times the displacement. -/
private lemma workBall_polygon (G : AdditiveLateralGeometry) (upper : Bool) {α₀ q₀ R₀ : ℝ} {q : ℂ}
    (hq₀ : 0 < q₀) (hq₀q : q₀ < ‖q‖) (hqR : ‖q‖ < R₀) (hre : 0 < q.re) (hα₀ : 0 < α₀)
    (hαt : α₀ ≤ G.tilt / 64) (hyq : -(α₀ * q.re) < (if upper then q.im else -q.im))
    (hpad : G.padding ≤ G.tilt) :
    Metric.ball q (G.padding / 2 * ‖q‖) ⊆
      additivePolygon G.factor G.slope G.obstacle G.tilt q₀ R₀ upper := by
  intro w hw
  have hδ : ‖w - q‖ < G.padding / 2 * ‖q‖ := by
    rwa [Metric.mem_ball, dist_eq_norm] at hw
  have ht := G.tilt_positive
  have ht1 := G.tilt_small
  have hqn : 0 ≤ ‖q‖ := norm_nonneg q
  have hR0 : 0 < R₀ := lt_trans (lt_trans hq₀ hq₀q) hqR
  have hpad2 : G.padding / 2 * ‖q‖ ≤ 1 / 16 * ‖q‖ :=
    mul_le_mul_of_nonneg_right (by linarith) hqn
  have hwn : ‖w‖ ≤ ‖w - q‖ + ‖q‖ := by
    have h := norm_add_le (w - q) q
    rwa [sub_add_cancel] at h
  have hwN : ‖w‖ < 2 * R₀ := by linarith
  have hwre : |w.re| < 2 * R₀ := lt_of_le_of_lt (Complex.abs_re_le_norm w) hwN
  have hwim : |w.im| < 2 * R₀ := lt_of_le_of_lt (Complex.abs_im_le_norm w) hwN
  have hf8 : 8 * R₀ < G.factor * R₀ := mul_lt_mul_of_pos_right G.factor_large hR0
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [neg_abs_le w.re]
  · linarith [le_abs_self w.re]
  · have hD : 6 * R₀ < G.factor * R₀ - |w.re| := by linarith
    have hS : 2 * (G.factor * R₀ - |w.re|) < G.slope * (G.factor * R₀ - |w.re|) :=
      mul_lt_mul_of_pos_right G.slope_large (by linarith)
    linarith
  · have hgq := workObstacle_lower G upper hq₀ hq₀q.le hre hα₀ hαt hyq
    have hδ' : (1 + G.tilt) * ‖w - q‖ < 5 / 8 * G.tilt * ‖q‖ := by
      have h1 : (1 + G.tilt) * ‖w - q‖ < (1 + G.tilt) * (G.padding / 2 * ‖q‖) :=
        mul_lt_mul_of_pos_left hδ (by linarith)
      have hp : (1 + G.tilt) * (G.padding / 2) ≤ 5 / 8 * G.tilt := by
        nlinarith [mul_le_mul_of_nonneg_left hpad (by linarith : (0:ℝ) ≤ 1 + G.tilt),
          mul_pos ht (by linarith : (0:ℝ) < 1 / 4 - G.tilt)]
      have h2 : (1 + G.tilt) * (G.padding / 2 * ‖q‖) ≤ 5 / 8 * G.tilt * ‖q‖ := by
        nlinarith [mul_le_mul_of_nonneg_right hp hqn]
      linarith
    have hre_d : |w.re - q.re| ≤ ‖w - q‖ := by
      have h := Complex.abs_re_le_norm (w - q)
      rwa [Complex.sub_re] at h
    have him_d : |w.im - q.im| ≤ ‖w - q‖ := by
      have h := Complex.abs_im_le_norm (w - q)
      rwa [Complex.sub_im] at h
    have hsign : |(if upper then w.im else -w.im) - (if upper then q.im else -q.im)| ≤ ‖w - q‖ := by
      cases upper
      · show |-w.im - -q.im| ≤ ‖w - q‖
        rw [show -w.im - -q.im = -(w.im - q.im) by ring, abs_neg]
        exact him_d
      · show |w.im - q.im| ≤ ‖w - q‖
        exact him_d
    have hab : |(|w.re|) - q.re| ≤ ‖w - q‖ := by
      have h := abs_abs_sub_abs_le_abs_sub w.re q.re
      rw [abs_of_pos hre] at h
      exact h.trans hre_d
    have hsa := (abs_le.1 hsign).1
    have hsr := (abs_le.1 hab).1
    have hmul : G.tilt * (q.re - ‖w - q‖) ≤ G.tilt * |w.re| :=
      mul_le_mul_of_nonneg_left (by linarith) ht.le
    linarith

/-- Linear estimate for the obstacle condition of the polygon. -/
private lemma workObstacle_aux {tilt α c p re y : ℝ} (htilt : 0 < tilt) (htilt1 : tilt < 1 / 8)
    (hαt : α ≤ tilt / 64) (hct : c ≤ tilt / 2) (hre : 0 < re)
    (hp : 0 ≤ p) (hpy : p ≤ re + |y|) (hy : -(α * re) < y) :
    c * p - tilt * re < y := by
  have hα1 : α ≤ 1 / 512 := by linarith
  rcases le_or_gt 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0] at hpy
    have h1 : c * p ≤ tilt / 2 * (re + y) := mul_le_mul hct hpy hp (by linarith)
    have h2 : 0 ≤ y * (1 - tilt / 2) := mul_nonneg hy0 (by linarith)
    have h3 : 0 < tilt * re := mul_pos htilt hre
    nlinarith
  · rw [abs_of_neg hy0] at hpy
    have hpy' : p ≤ (1 + α) * re := by nlinarith
    have h1 : c * p ≤ tilt / 2 * ((1 + α) * re) := mul_le_mul hct hpy' hp (by linarith)
    have hk : α ≤ tilt / 2 * (1 - α) := by nlinarith [mul_le_mul_of_nonneg_left hα1 htilt.le]
    have h2 : α * re ≤ tilt / 2 * (1 - α) * re := mul_le_mul_of_nonneg_right hk hre.le
    nlinarith

/-- A point of the right half-plane whose norm is below `R` and whose sign-adjusted imaginary part satisfies the
obstacle inequality lies in the polygon. -/
private lemma workMem_polygon {factor slope obstacle tilt p R : ℝ} {upper : Bool} {w : ℂ}
    (hf : 8 < factor) (hs : 2 < slope) (hR : ‖w‖ < R)
    (hob : obstacle * p - tilt * |w.re| < (if upper then w.im else -w.im)) :
    w ∈ additivePolygon factor slope obstacle tilt p R upper := by
  have hre := Complex.abs_re_le_norm w
  have him := Complex.abs_im_le_norm w
  have hR0 : 0 < R := lt_of_le_of_lt (norm_nonneg w) hR
  have hwR : |w.re| < R := lt_of_le_of_lt hre hR
  have hwI : |w.im| < R := lt_of_le_of_lt him hR
  have h8 : 8 * R < factor * R := by nlinarith
  have hfR : R < factor * R := by linarith
  have hX : 7 * R < factor * R - |w.re| := by linarith
  have hY : 14 * R < slope * (factor * R - |w.re|) := by
    nlinarith [mul_lt_mul_of_pos_right hs (by linarith : (0:ℝ) < factor * R - |w.re|)]
  refine ⟨?_, ?_, ?_, hob⟩
  · linarith [neg_abs_le w.re]
  · linarith [le_abs_self w.re]
  · linarith

/-- The modulus of `exp (-e log w)` for a rational exponent `e` and `w ≠ 0` is `‖w‖ ^ (-e)`. -/
private lemma workNormExpNegMulLog {e : ℚ} {w : ℂ} (hw : w ≠ 0) :
    ‖Complex.exp (-((e : ℚ) : ℂ) * Complex.log w)‖ = ‖w‖ ^ (-(e : ℝ)) := by
  rw [Complex.norm_exp, Real.rpow_def_of_pos (norm_pos_iff.2 hw)]
  congr 1
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im,
    Complex.log_re]
  ring

/-- The exponential of `-e L` times the exponential of `e L` is one. -/
private lemma workExpNegMul (e : ℚ) (L : ℂ) :
    Complex.exp (-((e : ℚ) : ℂ) * L) * Complex.exp (((e : ℚ) : ℂ) * L) = 1 := by
  rw [← Complex.exp_add, show -((e : ℚ) : ℂ) * L + ((e : ℚ) : ℂ) * L = 0 by ring, Complex.exp_zero]

/-- Each slow denominator divides the common denominator. -/
private lemma workDenom_dvd (S : AdditiveBSpec) (j : Fin S.slow.count) :
    (S.slow.exponent j).den ∣ additiveBDenominator S := by
  unfold additiveBDenominator
  exact dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _) _

/-- The exponent `d e` of the profile ratio carried by a nonnegative slow exponent is the real number `d e`. -/
private lemma workPositivePower_cast (S : AdditiveBSpec) (j : Fin S.slow.count)
    (hj : 0 ≤ S.slow.exponent j) :
    ((residualPositivePower S j : ℕ) : ℝ) =
      (additiveBDenominator S : ℝ) * ((S.slow.exponent j : ℚ) : ℝ) := by
  obtain ⟨k, hk⟩ := workDenom_dvd S j
  have hkey : S.slow.exponent j * (additiveBDenominator S : ℚ) =
      ((((S.slow.exponent j).num * (k : ℤ)) : ℤ) : ℚ) := by
    rw [hk]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  have hnn : 0 ≤ (S.slow.exponent j).num * (k : ℤ) :=
    mul_nonneg (Rat.num_nonneg.2 hj) (by positivity)
  have hN : ((residualPositivePower S j : ℕ) : ℤ) = (S.slow.exponent j).num * (k : ℤ) := by
    unfold residualPositivePower
    rw [hkey, Rat.num_intCast, Int.toNat_of_nonneg hnn]
  have hQ : ((residualPositivePower S j : ℕ) : ℚ) =
      S.slow.exponent j * (additiveBDenominator S : ℚ) := by
    rw [hkey]
    exact_mod_cast hN
  have hR := congrArg (fun q : ℚ => (q : ℝ)) hQ
  push_cast at hR
  linarith

/-- The positive slot of the inner point: if `‖z‖ ^ d R ≤ M ‖q‖`, the modulus of `z ^ N exp(-e log q) R^e` is at
most `M ^ e`, where `N = d e`. -/
private lemma workSlot_norm_le {z q : ℂ} {N d : ℕ} {R M : ℝ} {e : ℚ} (hq : q ≠ 0) (hR : 0 < R)
    (he : 0 ≤ (e : ℝ)) (hN : (N : ℝ) = (d : ℝ) * (e : ℝ)) (hM : ‖z‖ ^ d * R ≤ M * ‖q‖) :
    ‖z ^ N * Complex.exp (-((e : ℚ) : ℂ) * Complex.log q)‖ * R ^ (e : ℝ) ≤ M ^ (e : ℝ) := by
  have hqn : 0 < ‖q‖ := norm_pos_iff.2 hq
  have hzn : 0 ≤ ‖z‖ := norm_nonneg z
  have hX0 : 0 ≤ ‖z‖ ^ d * R / ‖q‖ := div_nonneg (by positivity) hqn.le
  have hXM : ‖z‖ ^ d * R / ‖q‖ ≤ M := (div_le_iff₀ hqn).2 hM
  have hkey : (‖z‖ ^ d * R / ‖q‖) ^ (e : ℝ) = ‖z‖ ^ N * ‖q‖ ^ (-(e : ℝ)) * R ^ (e : ℝ) := by
    rw [Real.div_rpow (by positivity) hqn.le, Real.mul_rpow (by positivity) hR.le,
      Real.rpow_neg hqn.le, ← Real.rpow_natCast ‖z‖ d, ← Real.rpow_mul hzn, ← hN,
      Real.rpow_natCast]
    ring
  rw [norm_mul, norm_pow, workNormExpNegMulLog hq, ← hkey]
  exact Real.rpow_le_rpow hX0 hXM he

/-- `|e_j|` is at most the natural bound of the room data. -/
private lemma workExponent_abs_le (S : AdditiveBSpec) (j : Fin S.slow.count) :
    |((S.slow.exponent j : ℚ) : ℝ)| ≤
      (additiveBRoomExponentBound (additiveBRoomData S) : ℝ) := by
  have h1 : ⌈|((S.slow.exponent j : ℚ) : ℝ)|⌉₊ ≤
      ∑ i : Fin S.slow.count, ⌈|((S.slow.exponent i : ℚ) : ℝ)|⌉₊ :=
    Finset.single_le_sum (f := fun i : Fin S.slow.count => ⌈|((S.slow.exponent i : ℚ) : ℝ)|⌉₊)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h2 : (∑ i : Fin S.slow.count, ⌈|((S.slow.exponent i : ℚ) : ℝ)|⌉₊) ≤
      additiveBRoomExponentBound (additiveBRoomData S) := by
    unfold additiveBRoomExponentBound additiveBRoomData
    exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  exact (Nat.le_ceil _).trans (by exact_mod_cast h1.trans h2)

/-- `additiveBSlowPoint` reads the inner point back from its independent slow arguments. -/
private lemma residualInner_decode (S : AdditiveBSpec) (q z : ℂ) (y : AdditiveBBoundedPoint S) (u : ℂ) :
    additiveBSlowPoint S (q / 2) q (residualInnerSlowArguments S q z y u) =
      residualInnerPoint S q z y u := by
  unfold additiveBSlowPoint residualInnerSlowArguments residualInnerPoint
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · funext i
        dsimp
        induction i using Fin.addCases with
        | left j =>
          rw [Fin.append_left, Fin.append_left]
          try rfl
        | right k =>
          unfold residualInnerAmplitudes
          rw [Fin.append_right, Fin.append_right, Fin.append_right, Fin.append_right]
          try rfl
  · dsimp
    rw [Fin.append_right, Fin.append_left]
    try rfl

/-- On the domain of the inner factors, for every admissible inner modulus, the inner point (state in the state room of the inner
families) is a working point of the formal library at the inner clock `q / 2`, its formal arguments are `residualInnerFormalArguments`, and
these lie in the formal box for every `‖z‖ < 8 r`.
Proof sketch (as `AdditiveA.innerPoint_working`). Decoding: `additiveBSlowPoint` of `residualInnerSlowArguments` is the inner point
(`Fin.append` lemmas). Working point: the parameter domain (estimates of `residualInnerPoint_mem`), the radial box with the formal radii
(`A.formal.profileRadius > 8 P.profileRadius`, the core fraction; the state within `residualStateRadius A = A.formal.ordinaryRadius / 2`, the
ordinary parameters within `7/4 c' P.ordinaryRadius`), and the padding ball `ball q (padding/2 · ‖q‖)` in the polygon of `q₀` (distance to the
obstacle line `≥ (tilt/2) ‖q‖`, as in A). Formal arguments: `lateralSlowProfiles` at `(q/2, q, a')`: positive weights `χ z^{d e} q^{-e}
exp (e L(q)) = χ z^{d e}` (`L(q) = log q` on the principal side, `AdditiveA.lateral_logarithm_eq_log`), negative `χ 2^{-e} exp (e (L(q) - L(q/2)))
= χ`, correction (weight `-1`) `2 δ exp (-(L(q) - L(q/2))) = δ`. Formal box: `|χ| (8 r)^{d e} < 4 A.formal.profileRadius` (core fraction),
state and ordinary parameters within `4 A.formal.ordinaryRadius`. Source: `06-additive.tex:666–694,773–787`. -/
theorem residualInnerPoint_working
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) :
    let d := additiveBDenominator S
    let r := additiveBChargeRadius d
    let θ₀ := additiveBChargeTheta0 Pc
    let α₀ := additiveBChargeAngle0 Pc
    let room := additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    ∀ (R q₀ R₀ : ℝ) (q z : ℂ) (w : ComplexSpace a) (u : ℂ), InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
      ResidualInnerAdmissible T q q₀ R₀ → (R₀ ≤ 2 * R ∨ R₀ ≤ 4 * ‖q‖) → u ∈ Metric.ball (S.stateCenter : ℂ) (residualStateRadius A) →
        additiveBSlowPoint S (q / 2) q (residualInnerSlowArguments S q z (additiveBComplexBounded C w) u) =
            residualInnerPoint S q z (additiveBComplexBounded C w) u ∧
          additiveBSlowWorkingPoint T A.formal.profileRadius A.formal.ordinaryRadius upper q₀ R₀ (q / 2) q
            (residualInnerSlowArguments S q z (additiveBComplexBounded C w) u) ∧
          additiveBFormalArguments T.geometry S upper q₀ R₀ (residualInnerPoint S q z (additiveBComplexBounded C w) u) =
            residualInnerFormalArguments S z (additiveBComplexBounded C w) u ∧
          ∀ z' : ℂ, ‖z'‖ < 8 * r → residualInnerFormalArguments S z' (additiveBComplexBounded C w) u ∈
            additiveBFormalBox S (4 * A.formal.profileRadius) (4 * A.formal.ordinaryRadius) := by
  intro d r θ₀ α₀ room R q₀ R₀ q z w u hz hw hadm hcase hu
  obtain ⟨hqin, -, hzr, hzd⟩ := hz
  obtain ⟨hθq, hyq⟩ : θ₀ < q.re ∧ -(α₀ * q.re) < (if upper then q.im else -q.im) := hqin
  obtain ⟨hthr, hq4, hqq₀, h4⟩ := hadm
  have hθ3 : (3 : ℝ) ≤ θ₀ := by
    change 3 ≤ additiveBChargeTheta0 Pc
    unfold additiveBChargeTheta0
    exact le_max_left _ _
  have hαpos : 0 < α₀ := by
    change 0 < additiveBChargeAngle0 Pc
    exact additiveBChargeAngle0_pos Pc
  have hαt : α₀ ≤ T.geometry.tilt / 64 := by
    change additiveBChargeAngle0 Pc ≤ T.geometry.tilt / 64
    unfold additiveBChargeAngle0
    have hhalf : Pc.angle / 2 ≤ (T.geometry.tilt / 64) / 2 :=
      div_le_div_of_nonneg_right Pc.angle_small (by norm_num)
    have htilt0 : (0 : ℝ) ≤ T.geometry.tilt := le_of_lt T.geometry.tilt_positive
    have hrest : (T.geometry.tilt / 64) / 2 ≤ T.geometry.tilt / 64 := by
      calc (T.geometry.tilt / 64) / 2 = T.geometry.tilt * ((1 / 64) / 2) := by ring
        _ ≤ T.geometry.tilt * (1 / 64) := mul_le_mul_of_nonneg_left (by norm_num) htilt0
        _ = T.geometry.tilt / 64 := by ring
    exact (min_le_left _ _).trans (hhalf.trans hrest)
  have hq_re : 0 < q.re := by linarith only [hθq, hθ3]
  have hq0 : 0 < q₀ := by linarith only [hthr, T.geometry.threshold_large]
  have hqpos : 0 < ‖q‖ := by linarith only [hqq₀, hq0]
  have hqne : q ≠ 0 := norm_pos_iff.1 hqpos
  have hqR : ‖q‖ < R₀ := by
    have h1 : ‖q‖ < 4 * q₀ := by linarith only [hq4]
    exact h1.trans h4
  have hR0 : 0 < R₀ := by linarith only [hqR, hqpos]
  have hd1 : 1 ≤ d := additiveBDenominator_pos S
  have hr_def : r = 16 * (d : ℝ) + 32 := rfl
  have hr32 : (32 : ℝ) ≤ r := by
    rw [hr_def]
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith only [hd0]
  have hrpos : 0 < r := by linarith only [hr32]
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = (8 * r) ^ d := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by
    rw [hMdef]
    exact one_le_pow₀ (by
      calc (1 : ℝ) ≤ 32 := by norm_num
        _ ≤ r := hr32
        _ ≤ 8 * r := le_mul_of_one_le_left (le_trans (by norm_num) hr32) (by norm_num))
  have hM256 : 256 ≤ M := by
    rw [hMdef]
    have hbase : (1 : ℝ) ≤ 8 * r := by linarith only [hr32]
    have h := le_self_pow₀ hbase (show d ≠ 0 by omega)
    linarith only [h, hr32]
  obtain ⟨E, hEdef⟩ : ∃ E : ℕ, E = additiveBRoomExponentBound (additiveBRoomData S) := ⟨_, rfl⟩
  obtain ⟨Kpow, hKdef⟩ : ∃ Kpow : ℝ, Kpow = M ^ E := ⟨_, rfl⟩
  have hK1 : 1 ≤ Kpow := by
    rw [hKdef]
    exact one_le_pow₀ hM1
  have hK0 : 0 ≤ Kpow := by linarith only [hK1]
  have hEb : ∀ j : Fin S.slow.count, |((S.slow.exponent j : ℚ) : ℝ)| ≤ (E : ℝ) := fun j => by
    rw [hEdef]
    exact workExponent_abs_le S j
  have hcc' : c' ≤ additiveBChargeRoomFraction (additiveBRoomData S) /
      (8 * r) ^ (d * (1 + E)) := by
    rw [hEdef]
    exact hcc
  have hpF : additiveBChargeRoomFraction (additiveBRoomData S) ≤ 1 / 4096 := by
    unfold additiveBChargeRoomFraction
    exact min_le_left _ _
  have hQpos : 0 < (8 * r) ^ (d * (1 + E)) := by positivity
  have hcQ := (le_div_iff₀ hQpos).1 hcc'
  have hQ : (8 * r) ^ (d * (1 + E)) = Kpow * M := by
    rw [hKdef, hMdef, pow_mul, add_comm, pow_succ]
  have hcK : c' * Kpow ≤ 1 / 4096 := by
    have h1 : c' * Kpow ≤ c' * (Kpow * M) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hK0 hM1) hc'.le
    exact h1.trans (by rw [← hQ]; exact hcQ.trans hpF)
  have hc'small : c' ≤ 1 / 4096 :=
    (le_mul_of_one_le_right hc'.le hK1).trans hcK
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ,
      m = min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) := ⟨_, rfl⟩
  have hm_pos : 0 < m := by
    rw [hmdef]
    exact lt_min
      (lt_min (lt_min P.profileRadius_positive A.formal.fastRadius_positive) T.geometry.tilt_positive)
      (mul_pos (div_pos P.ordinaryRadius_positive T.stateRadius_positive) A.formal.fastRadius_positive)
  have hm_P : m ≤ P.profileRadius := by
    rw [hmdef]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hPρ : P.profileRadius < A.formal.profileRadius := by
    linarith only [P.profile_inside, P.profileRadius_positive]
  have hρT : A.formal.profileRadius < T.profileRadius := by
    linarith only [A.formal.profileRoom, A.formal.profileRadius_positive]
  have hPord : P.ordinaryRadius < A.formal.ordinaryRadius := by
    linarith only [P.ordinary_inside, P.ordinaryRadius_positive]
  have hordT : 8 * A.formal.ordinaryRadius < T.parameterRadius :=
    A.formal.ordinaryRoom.trans_le (min_le_left _ _)
  have hstateT : 8 * A.formal.ordinaryRadius < T.stateRadius :=
    A.formal.ordinaryRoom.trans_le (min_le_right _ _)
  have hPT : P.ordinaryRadius < T.parameterRadius := by
    linarith only [P.ordinary_inside, hordT, P.ordinaryRadius_positive]
  have hρ0 : 0 ≤ 7 / 4 * (c' * m) := by
    have hcm : 0 ≤ c' * m := mul_nonneg hc'.le hm_pos.le
    linarith only [hcm]
  have hrK : 7 / 4 * (c' * m) * Kpow < m := by
    have hmul : 7 / 4 * (c' * m) * Kpow = m * (7 / 4 * (c' * Kpow)) := by ring
    rw [hmul]
    have hck : 7 / 4 * (c' * Kpow) ≤ 7 / 4 * (1 / 4096) :=
      mul_le_mul_of_nonneg_left hcK (by norm_num)
    have hlt : (7 : ℝ) / 4 * (1 / 4096) < 1 := by norm_num
    calc m * (7 / 4 * (c' * Kpow)) ≤ m * (7 / 4 * (1 / 4096)) :=
          mul_le_mul_of_nonneg_left hck hm_pos.le
      _ < m * 1 := mul_lt_mul_of_pos_left hlt hm_pos
      _ = m := mul_one _
  have hcore : 7 / 4 * (c' * m) * Kpow < A.formal.profileRadius :=
    (hrK.trans_le hm_P).trans hPρ
  set y := additiveBComplexBounded C w
  unfold room at hw
  rw [additiveBChargeRoom, Set.mem_preimage, ← hmdef] at hw
  simp only [additiveBBoundedBox, Set.mem_setOf_eq] at hw
  obtain ⟨hδ, hχ, -, -, -, hη⟩ := hw
  have hχj : ∀ j : Fin S.slow.count, ‖y.2.1 j‖ < 7 / 4 * (c' * m) := fun j =>
    (norm_le_pi_norm y.2.1 j).trans_lt hχ
  have hu_norm : ‖u - (S.stateCenter : ℂ)‖ < A.formal.ordinaryRadius / 2 := by
    rw [Metric.mem_ball, dist_eq_norm, residualStateRadius] at hu
    exact hu
  have huT : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius := by
    linarith only [hu_norm, hstateT, A.formal.ordinaryRadius_positive]
  have h74 : 7 / 4 * c' ≤ 1 := by linarith only [hc'small]
  have hηle : 7 / 4 * (c' * P.ordinaryRadius) ≤ P.ordinaryRadius := by
    calc 7 / 4 * (c' * P.ordinaryRadius) = (7 / 4 * c') * P.ordinaryRadius := by ring
      _ ≤ 1 * P.ordinaryRadius := mul_le_mul_of_nonneg_right h74 P.ordinaryRadius_positive.le
      _ = P.ordinaryRadius := one_mul _
  have hηT : ‖y.2.2.2.2.2 - complexify S.parameterCenter‖ < T.parameterRadius :=
    (hη.trans_le hηle).trans hPT
  have hηF : ‖y.2.2.2.2.2 - complexify S.parameterCenter‖ < A.formal.ordinaryRadius :=
    (hη.trans_le hηle).trans hPord
  have hzM : ‖z‖ ^ d * R₀ ≤ M * ‖q‖ := by
    rcases hcase with h | h
    · have h1 : ‖z‖ ^ d * R₀ ≤ ‖z‖ ^ d * (2 * R) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      have h128 : ‖z‖ ^ d * (2 * R) < 256 * ‖q‖ := by linarith only [hzd]
      have h3 : 256 * ‖q‖ ≤ M * ‖q‖ := mul_le_mul_of_nonneg_right hM256 hqpos.le
      linarith only [h1, h128, h3]
    · have h1 : ‖z‖ ^ d * R₀ ≤ ‖z‖ ^ d * (4 * ‖q‖) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      have h2 : ‖z‖ ^ d ≤ (2 * r) ^ d := pow_le_pow_left₀ (norm_nonneg z) (by linarith only [hzr]) d
      have h3 : ‖z‖ ^ d * (4 * ‖q‖) ≤ (2 * r) ^ d * (4 * ‖q‖) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      have h4' : 4 * (2 * r) ^ d ≤ (8 * r) ^ d := by
        have hfac : (8 * r) ^ d = 4 ^ d * (2 * r) ^ d := by
          rw [← mul_pow]
          ring_nf
        have h4d : (4 : ℝ) ≤ 4 ^ d := by
          calc (4 : ℝ) = 4 ^ 1 := by norm_num
            _ ≤ 4 ^ d := pow_le_pow_right₀ (by norm_num) hd1
        rw [hfac]
        exact mul_le_mul_of_nonneg_right h4d (by positivity)
      have h5 : (4 * (2 * r) ^ d) * ‖q‖ ≤ (8 * r) ^ d * ‖q‖ :=
        mul_le_mul_of_nonneg_right h4' hqpos.le
      rw [hMdef]
      linarith only [h1, h3, h5]
  have hyabs : |(if upper then q.im else -q.im)| = |q.im| := by cases upper <;> simp
  have hpy : q₀ ≤ q.re + |(if upper then q.im else -q.im)| := by
    have hn := Complex.norm_le_abs_re_add_abs_im q
    rw [abs_of_pos hq_re] at hn
    rw [hyabs]
    linarith only [hn, hqq₀]
  have hob_q : T.geometry.obstacle * q₀ - T.geometry.tilt * |q.re| <
      (if upper then q.im else -q.im) := by
    rw [abs_of_pos hq_re]
    exact workObstacle_aux T.geometry.tilt_positive T.geometry.tilt_small hαt
      ((le_of_lt T.geometry.obstacle_small).trans
        (div_le_div_of_nonneg_left (le_of_lt T.geometry.tilt_positive) (by norm_num) (by norm_num)))
      hq_re hq0.le hpy hyq
  have hpoly_q : q ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
      T.geometry.tilt q₀ R₀ upper :=
    workMem_polygon T.geometry.factor_large T.geometry.slope_large hqR hob_q
  have hnhalf : ‖q / 2‖ = ‖q‖ / 2 := by
    rw [norm_div]
    norm_num
  have hob_half : T.geometry.obstacle * q₀ - T.geometry.tilt * |(q / 2).re| <
      (if upper then (q / 2).im else -(q / 2).im) := by
    simp only [Complex.div_ofNat_re, Complex.div_ofNat_im]
    rw [abs_of_pos (by linarith only [hq_re] : (0 : ℝ) < q.re / 2)]
    have hA := workObstacle_aux (c := 2 * T.geometry.obstacle) T.geometry.tilt_positive
      T.geometry.tilt_small hαt
      (calc 2 * T.geometry.obstacle ≤ 2 * (T.geometry.tilt / 4) :=
          mul_le_mul_of_nonneg_left (le_of_lt T.geometry.obstacle_small) (by norm_num)
        _ = T.geometry.tilt / 2 := by ring)
      hq_re hq0.le hpy hyq
    have hyh : (if upper then q.im / 2 else -(q.im / 2)) =
        (if upper then q.im else -q.im) / 2 := by
      split_ifs <;> ring
    rw [hyh]
    linarith only [hA]
  have hpoly_half : q / 2 ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
      T.geometry.tilt q₀ R₀ upper :=
    workMem_polygon T.geometry.factor_large T.geometry.slope_large
      (by rw [hnhalf]; linarith only [hqR, hqpos]) hob_half
  have hinner : q / 2 ∈ T.geometry.innerRoom upper q₀ R₀ := by
    unfold AdditiveLateralGeometry.innerRoom
    rw [Set.mem_setOf_eq]
    refine ⟨hpoly_half, ?_, ?_⟩
    · rw [hnhalf]
      linarith only [hqq₀]
    · rw [hnhalf]
      linarith only [hq4]
  have hdom : q ∈ T.geometry.domain upper q₀ R₀ := by
    unfold AdditiveLateralGeometry.domain additiveExtendedPolygon
    exact Or.inl (Or.inl hpoly_q)
  have hscale : ∀ i : Fin (S.slow.count + 1),
      ‖residualInnerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension i) *
        (if 0 < additiveSlowWeight S.slow i then
          (((Real.rpow R₀ (additiveSlowWeight S.slow i : ℝ)) : ℝ) : ℂ) else 1)‖ <
        A.formal.profileRadius := by
    intro i
    induction i using Fin.addCases with
    | left j =>
      have hwj : additiveSlowWeight S.slow (Fin.castAdd 1 j) = S.slow.exponent j := by
        unfold additiveSlowWeight
        rw [Fin.append_left]
      have hamp : residualInnerAmplitudes S q z y
          (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 j)) =
          y.2.1 j * (if S.slow.exponent j < 0 then
            Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log 2)
          else z ^ residualPositivePower S j *
            Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q)) := by
        unfold residualInnerAmplitudes
        rw [Fin.append_left, Fin.append_left]
      rw [hamp, hwj]
      rcases lt_or_ge (S.slow.exponent j) 0 with he | he
      · have hF : ¬ (0 < S.slow.exponent j) := not_lt.2 he.le
        have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [if_pos he, if_neg hF, mul_one, norm_mul, workNormExpNegMulLog (w := 2) two_ne_zero, h2]
        have hE2 : (2 : ℝ) ^ (-((S.slow.exponent j : ℚ) : ℝ)) ≤ Kpow := by
          have h1 : (2 : ℝ) ^ (-((S.slow.exponent j : ℚ) : ℝ)) ≤ (2 : ℝ) ^ (E : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by linarith only [neg_le_abs ((S.slow.exponent j : ℚ) : ℝ), hEb j])
          rw [Real.rpow_natCast] at h1
          have h2' : (2 : ℝ) ^ E ≤ M ^ E := pow_le_pow_left₀ (by norm_num) (by linarith only [hM256]) E
          rw [hKdef]
          linarith only [h1, h2']
        have hχK : ‖y.2.1 j‖ * (2 : ℝ) ^ (-((S.slow.exponent j : ℚ) : ℝ)) ≤
            7 / 4 * (c' * m) * Kpow :=
          mul_le_mul (hχj j).le hE2 (by positivity) hρ0
        exact lt_of_le_of_lt hχK hcore
      · have hnn : ¬ (S.slow.exponent j < 0) := not_lt.2 he
        have he' : (0 : ℝ) ≤ ((S.slow.exponent j : ℚ) : ℝ) := Rat.cast_nonneg.2 he
        have hF : (if 0 < S.slow.exponent j then
              ((Real.rpow R₀ ((S.slow.exponent j : ℚ) : ℝ) : ℝ) : ℂ) else 1) =
            ((Real.rpow R₀ ((S.slow.exponent j : ℚ) : ℝ) : ℝ) : ℂ) := by
          rcases he.eq_or_lt with h0 | hpos
          · rw [← h0]
            simp
          · rw [if_pos hpos]
        set Aq := z ^ residualPositivePower S j *
          Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q) with hAq
        have hFnn : (0 : ℝ) ≤ Real.rpow R₀ ((S.slow.exponent j : ℚ) : ℝ) :=
          Real.rpow_nonneg hR0.le _
        rw [if_neg hnn, hF, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hFnn]
        have hslot := workSlot_norm_le (z := z) (q := q) (N := residualPositivePower S j) (d := d)
          (R := R₀) (M := M) (e := S.slow.exponent j) hqne hR0 he'
          (workPositivePower_cast S j he) hzM
        have hMe : M ^ ((S.slow.exponent j : ℚ) : ℝ) ≤ Kpow := by
          have hEj : ((S.slow.exponent j : ℚ) : ℝ) ≤ (E : ℝ) := (le_abs_self _).trans (hEb j)
          rw [hKdef, ← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hM1 hEj
        have hprod : ‖Aq‖ * Real.rpow R₀ ((S.slow.exponent j : ℚ) : ℝ) ≤ Kpow := hslot.trans hMe
        have hmul : ‖y.2.1 j‖ * (‖Aq‖ * Real.rpow R₀ ((S.slow.exponent j : ℚ) : ℝ)) ≤
            7 / 4 * (c' * m) * Kpow :=
          mul_le_mul (hχj j).le hprod (by positivity) hρ0
        rw [mul_assoc]
        exact lt_of_le_of_lt hmul hcore
    | right k =>
      obtain rfl : k = 0 := Subsingleton.elim _ _
      have hw_last : additiveSlowWeight S.slow (Fin.natAdd S.slow.count 0) = -1 := by
        unfold additiveSlowWeight
        rw [Fin.append_right]
      have hamp : residualInnerAmplitudes S q z y
          (Fin.castAdd S.ordinaryDimension (Fin.natAdd S.slow.count 0)) = 2 * y.1 := by
        unfold residualInnerAmplitudes
        rw [Fin.append_left, Fin.append_right]
      rw [hamp, hw_last, if_neg (by norm_num), mul_one, norm_mul]
      have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2n]
      have h1 : 2 * ‖y.1‖ < 2 * (7 / 4 * (c' * m)) :=
        mul_lt_mul_of_pos_left hδ (by norm_num)
      have h2eq : 2 * (7 / 4 * (c' * m)) = (7 / 2) * c' * m := by ring
      have h3 : (7 / 2) * c' * m ≤ (7 / 2) * (1 / 4096) * m :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hc'small (by norm_num)) hm_pos.le
      have h4lt : (7 / 2) * (1 / 4096) * m < m := by
        have hnum : (7 : ℝ) / 2 * (1 / 4096) < 1 := by norm_num
        calc (7 / 2) * (1 / 4096) * m < 1 * m := mul_lt_mul_of_pos_right hnum hm_pos
          _ = m := one_mul _
      linarith only [h1, h2eq, h3, h4lt, hm_P, hPρ]
  have hprof : ‖(fun i : Fin (S.slow.count + 1) =>
      residualInnerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension i) *
        (if 0 < additiveSlowWeight S.slow i then
          (((Real.rpow R₀ (additiveSlowWeight S.slow i : ℝ)) : ℝ) : ℂ) else 1))‖ <
        A.formal.profileRadius :=
    (pi_norm_lt_iff A.formal.profileRadius_positive).2 hscale
  have hprofT : ‖(fun i : Fin (S.slow.count + 1) =>
      residualInnerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension i) *
        (if 0 < additiveSlowWeight S.slow i then
          (((Real.rpow R₀ (additiveSlowWeight S.slow i : ℝ)) : ℝ) : ℂ) else 1))‖ <
        T.profileRadius :=
    hprof.trans hρT
  have hpar_eq : (fun i : Fin S.ordinaryDimension =>
      residualInnerAmplitudes S q z y (Fin.natAdd (S.slow.count + 1) i)) = y.2.2.2.2.2 := by
    funext i
    unfold residualInnerAmplitudes
    rw [Fin.append_right]
  have hbox_amp : residualInnerAmplitudes S q z y ∈ radialProfileBox S.slow
      (complexify S.parameterCenter) T.profileRadius T.parameterRadius R₀ := by
    unfold radialProfileBox
    rw [Set.mem_setOf_eq]
    refine ⟨hprofT, ?_⟩
    rw [hpar_eq]
    exact hηT
  have hmem : residualInnerPoint S q z y u ∈ additiveBParameterDomain T.geometry S
      T.profileRadius T.parameterRadius T.stateRadius upper q₀ R₀ := by
    unfold additiveBParameterDomain residualInnerPoint
    rw [Set.mem_setOf_eq]
    exact ⟨hinner, hdom, hbox_amp, huT⟩
  have hdec : additiveBSlowPoint S (q / 2) q (residualInnerSlowArguments S q z y u) =
      residualInnerPoint S q z y u :=
    residualInner_decode S q z y u
  have hscale_args : (fun i : Fin (S.slow.count + 1) =>
      residualInnerSlowArguments S q z y u (Fin.castAdd (1 + S.ordinaryDimension) i) *
        (if 0 < additiveSlowWeight S.slow i then
          (((Real.rpow R₀ (additiveSlowWeight S.slow i : ℝ)) : ℝ) : ℂ) else 1)) =
      (fun i : Fin (S.slow.count + 1) =>
        residualInnerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension i) *
          (if 0 < additiveSlowWeight S.slow i then
            (((Real.rpow R₀ (additiveSlowWeight S.slow i : ℝ)) : ℝ) : ℂ) else 1)) := by
    funext i
    congr 1
    unfold residualInnerSlowArguments
    rw [Fin.append_left]
  have hord_comp : ∀ i : Fin (1 + S.ordinaryDimension),
      ‖(Fin.append (fun _ : Fin 1 => u) y.2.2.2.2.2) i - (additiveBSlowCenter S) i‖ <
        A.formal.ordinaryRadius := by
    intro i
    induction i using Fin.addCases with
    | left k =>
      obtain rfl : k = 0 := Subsingleton.elim _ _
      rw [Fin.append_left, additiveBSlowCenter, Fin.append_left]
      exact hu_norm.trans (half_lt_self A.formal.ordinaryRadius_positive)
    | right j =>
      rw [Fin.append_right, additiveBSlowCenter, Fin.append_right]
      exact (norm_le_pi_norm (y.2.2.2.2.2 - complexify S.parameterCenter) j).trans_lt hηF
  have hord_norm : ‖(fun i : Fin (1 + S.ordinaryDimension) =>
      residualInnerSlowArguments S q z y u (Fin.natAdd (S.slow.count + 1) i) -
        additiveBSlowCenter S i)‖ < A.formal.ordinaryRadius := by
    have hfun : (fun i : Fin (1 + S.ordinaryDimension) =>
        residualInnerSlowArguments S q z y u (Fin.natAdd (S.slow.count + 1) i) -
          additiveBSlowCenter S i) =
        (fun i => (Fin.append (fun _ : Fin 1 => u) y.2.2.2.2.2) i - additiveBSlowCenter S i) := by
      funext i
      unfold residualInnerSlowArguments
      rw [Fin.append_right]
    rw [hfun]
    exact (pi_norm_lt_iff A.formal.ordinaryRadius_positive).2 hord_comp
  have hbox_args : residualInnerSlowArguments S q z y u ∈ radialProfileBox S.slow
      (additiveBSlowCenter S) A.formal.profileRadius A.formal.ordinaryRadius R₀ := by
    unfold radialProfileBox
    rw [Set.mem_setOf_eq]
    rw [hscale_args]
    exact ⟨hprof, hord_norm⟩
  have hpad : T.geometry.padding ≤ T.geometry.tilt :=
    workPadding_le T.geometry upper hthr h4
  have hball : Metric.ball q (T.geometry.padding / 2 * ‖q‖) ⊆
      additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle T.geometry.tilt
        q₀ R₀ upper :=
    workBall_polygon T.geometry upper hq0 hqq₀ hqR hq_re hαpos hαt hyq hpad
  have hwork : additiveBSlowWorkingPoint T A.formal.profileRadius A.formal.ordinaryRadius upper
      q₀ R₀ (q / 2) q (residualInnerSlowArguments S q z y u) := by
    unfold additiveBSlowWorkingPoint
    refine ⟨?_, hbox_args, hball⟩
    rw [hdec]
    exact hmem
  have hhalf_re : 0 < (q / 2).re := by
    rw [Complex.div_ofNat_re]
    linarith only [hq_re]
  have hL : T.geometry.logarithm upper q₀ R₀ q = Complex.log q :=
    Hilbert16.AdditiveA.lateral_logarithm_eq_log T.geometry upper hthr h4 hpoly_q (Or.inl hq_re)
  have hLh : T.geometry.logarithm upper q₀ R₀ (q / 2) = Complex.log (q / 2) :=
    Hilbert16.AdditiveA.lateral_logarithm_eq_log T.geometry upper hthr h4 hpoly_half (Or.inl hhalf_re)
  have hl2 : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
    have h := Complex.ofReal_log (x := 2) (by norm_num)
    rw [Complex.ofReal_ofNat] at h
    exact h.symm
  have hlog2 : Complex.log (q / 2) = Complex.log q - Complex.log 2 := by
    have h : q / 2 = (((2 : ℝ)⁻¹ : ℝ) : ℂ) * q := by
      push_cast
      ring
    rw [h, Complex.log_ofReal_mul (by norm_num) hqne, Real.log_inv, Complex.ofReal_neg, hl2]
    ring
  have hformal : additiveBFormalArguments T.geometry S upper q₀ R₀ (residualInnerPoint S q z y u) =
      residualInnerFormalArguments S z y u := by
    have hprof_eq : lateralSlowProfiles T.geometry S.slow upper q₀ R₀
        (q / 2, q, residualInnerAmplitudes S q z y) =
        Fin.append (fun j : Fin S.slow.count => y.2.1 j *
          (if S.slow.exponent j < 0 then 1 else z ^ residualPositivePower S j))
          (fun _ : Fin 1 => y.1) := by
      funext i
      induction i using Fin.addCases with
      | left j =>
        have hamp : residualInnerAmplitudes S q z y
            (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 j)) =
            y.2.1 j * (if S.slow.exponent j < 0 then
              Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log 2)
            else z ^ residualPositivePower S j *
              Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q)) := by
          unfold residualInnerAmplitudes
          rw [Fin.append_left, Fin.append_left]
        have hwj : additiveSlowWeight S.slow (Fin.castAdd 1 j) = S.slow.exponent j := by
          unfold additiveSlowWeight
          rw [Fin.append_left]
        simp only [lateralSlowProfiles, Fin.append_left]
        rw [hamp, hwj, hL, hLh, hlog2]
        by_cases he : S.slow.exponent j < 0
        · have hn : ¬ (0 < S.slow.exponent j) := not_lt.2 he.le
          simp only [he, hn, ↓reduceIte]
          have h2 : Complex.log q - (Complex.log q - Complex.log 2) = Complex.log 2 := by ring
          rw [h2, mul_assoc, workExpNegMul, mul_one]
        · have hn0 : 0 ≤ S.slow.exponent j := not_lt.1 he
          simp only [he, ↓reduceIte]
          rcases hn0.lt_or_eq with hpos | h0
          · simp only [hpos, ↓reduceIte]
            linear_combination (y.2.1 j * z ^ residualPositivePower S j) *
              workExpNegMul (S.slow.exponent j) (Complex.log q)
          · rw [← h0]
            simp
      | right k =>
        obtain rfl : k = 0 := Subsingleton.elim _ _
        have hamp : residualInnerAmplitudes S q z y
            (Fin.castAdd S.ordinaryDimension (Fin.natAdd S.slow.count 0)) = 2 * y.1 := by
          unfold residualInnerAmplitudes
          rw [Fin.append_left, Fin.append_right]
        have hw_last : additiveSlowWeight S.slow (Fin.natAdd S.slow.count 0) = -1 := by
          unfold additiveSlowWeight
          rw [Fin.append_right]
        simp only [lateralSlowProfiles, Fin.append_right]
        rw [hamp, hw_last, hL, hLh, hlog2]
        have hn : ¬ (0 < (-1 : ℚ)) := by norm_num
        simp only [hn, ↓reduceIte]
        have h2 : Complex.log q - (Complex.log q - Complex.log 2) = Complex.log 2 := by ring
        rw [h2]
        push_cast
        rw [neg_one_mul, Complex.exp_neg, Complex.exp_log (show (2 : ℂ) ≠ 0 by norm_num)]
        ring
    simp only [additiveBFormalArguments, residualInnerFormalArguments, residualInnerPoint]
    rw [hprof_eq, hpar_eq]
  have h4ρ : A.formal.profileRadius < 4 * A.formal.profileRadius := by
    linarith only [A.formal.profileRadius_positive]
  have h4o : A.formal.ordinaryRadius < 4 * A.formal.ordinaryRadius := by
    linarith only [A.formal.ordinaryRadius_positive]
  have hord4 : ‖(fun i : Fin (1 + S.ordinaryDimension) =>
      (Fin.append (fun _ : Fin 1 => u) y.2.2.2.2.2) i - additiveBSlowCenter S i)‖ <
        4 * A.formal.ordinaryRadius :=
    ((pi_norm_lt_iff A.formal.ordinaryRadius_positive).2 hord_comp).trans h4o
  refine ⟨hdec, hwork, hformal, ?_⟩
  intro z' hz8
  have hz8le : ‖z'‖ ≤ 8 * r := le_of_lt hz8
  have hraw : ∀ i : Fin (S.slow.count + 1),
      ‖(Fin.append (fun j : Fin S.slow.count => y.2.1 j *
          (if S.slow.exponent j < 0 then 1 else z' ^ residualPositivePower S j))
        (fun _ : Fin 1 => y.1)) i‖ < A.formal.profileRadius := by
    intro i
    induction i using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      rcases lt_or_ge (S.slow.exponent j) 0 with he | he
      · rw [if_pos he, mul_one]
        exact ((hχj j).trans_le (le_mul_of_one_le_right hρ0 hK1)).trans hcore
      · rw [if_neg (not_lt.2 he), norm_mul, norm_pow]
        have hNle : ‖z'‖ ^ residualPositivePower S j ≤ Kpow := by
          have hpow : (8 * r) ^ residualPositivePower S j =
              M ^ ((S.slow.exponent j : ℚ) : ℝ) := by
            rw [← Real.rpow_natCast, workPositivePower_cast S j he,
              Real.rpow_mul (le_of_lt (mul_pos (by norm_num : (0 : ℝ) < 8) hrpos))]
            have hinner : (8 * r) ^ (additiveBDenominator S : ℝ) = M := by
              rw [Real.rpow_natCast]
              have hd : d = additiveBDenominator S := rfl
              rw [← hd, ← hMdef]
              try rfl
            rw [hinner]
            try rfl
          have h8 : ‖z'‖ ^ residualPositivePower S j ≤ (8 * r) ^ residualPositivePower S j :=
            pow_le_pow_left₀ (norm_nonneg z') hz8le _
          have hMe : M ^ ((S.slow.exponent j : ℚ) : ℝ) ≤ Kpow := by
            have hEj : ((S.slow.exponent j : ℚ) : ℝ) ≤ (E : ℝ) := (le_abs_self _).trans (hEb j)
            rw [hKdef, ← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le hM1 hEj
          exact h8.trans (hpow.trans_le hMe)
        have hχK : ‖y.2.1 j‖ * ‖z'‖ ^ residualPositivePower S j ≤
            ‖y.2.1 j‖ * Kpow :=
          mul_le_mul_of_nonneg_left hNle (norm_nonneg _)
        have hχcore : ‖y.2.1 j‖ * Kpow < 7 / 4 * (c' * m) * Kpow :=
          mul_lt_mul_of_pos_right (hχj j) (by linarith only [hK1])
        exact (lt_of_le_of_lt hχK hχcore).trans hcore
    | right k =>
      obtain rfl : k = 0 := Subsingleton.elim _ _
      rw [Fin.append_right]
      exact hδ.trans (lt_of_le_of_lt (le_mul_of_one_le_right hρ0 hK1) hcore)
  have hraw_norm : ‖Fin.append (fun j : Fin S.slow.count => y.2.1 j *
      (if S.slow.exponent j < 0 then 1 else z' ^ residualPositivePower S j))
      (fun _ : Fin 1 => y.1)‖ < 4 * A.formal.profileRadius :=
    ((pi_norm_lt_iff A.formal.profileRadius_positive).2 hraw).trans h4ρ
  unfold additiveBFormalBox residualInnerFormalArguments
  rw [Set.mem_setOf_eq]
  refine ⟨?_, ?_⟩
  · have hfun : (fun i : Fin (S.slow.count + 1) =>
        (Fin.append (Fin.append (fun j : Fin S.slow.count => y.2.1 j *
            (if S.slow.exponent j < 0 then 1 else z' ^ residualPositivePower S j))
          (fun _ : Fin 1 => y.1))
          (Fin.append (fun _ : Fin 1 => u) y.2.2.2.2.2))
          (Fin.castAdd (1 + S.ordinaryDimension) i)) =
        Fin.append (fun j : Fin S.slow.count => y.2.1 j *
          (if S.slow.exponent j < 0 then 1 else z' ^ residualPositivePower S j))
          (fun _ : Fin 1 => y.1) := by
      funext i
      rw [Fin.append_left]
    rw [hfun]
    exact hraw_norm
  · have hproj : (fun i : Fin (1 + S.ordinaryDimension) =>
        (Fin.append (Fin.append (fun j : Fin S.slow.count => y.2.1 j *
            (if S.slow.exponent j < 0 then 1 else z' ^ residualPositivePower S j))
          (fun _ : Fin 1 => y.1))
          (Fin.append (fun _ : Fin 1 => u) y.2.2.2.2.2))
          (Fin.natAdd (S.slow.count + 1) i)) =
        Fin.append (fun _ : Fin 1 => u) y.2.2.2.2.2 := by
      funext i
      rw [Fin.append_right]
    have hsub :
        (fun i : Fin (1 + S.ordinaryDimension) =>
          (Fin.append (Fin.append (fun j : Fin S.slow.count => y.2.1 j *
              (if S.slow.exponent j < 0 then 1 else z' ^ residualPositivePower S j))
            (fun _ : Fin 1 => y.1))
            (Fin.append (fun _ : Fin 1 => u) y.2.2.2.2.2))
            (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S =
        (fun i => (Fin.append (fun _ : Fin 1 => u) y.2.2.2.2.2) i - additiveBSlowCenter S i) := by
      rw [hproj]
      try rfl
    rw [hsub]
    exact hord4

end Hilbert16.AdditiveB
