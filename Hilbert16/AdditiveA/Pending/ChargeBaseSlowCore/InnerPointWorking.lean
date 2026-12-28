import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageExistence
import Hilbert16.AdditiveA.PassageRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerPointMem
import Hilbert16.AdditiveA.Pending.PrincipalLog
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAWorkingPoint
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.LateralFormalArguments
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # The inner point as a working point of the formal rooms -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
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

/-- The modulus of `exp (-e log w)` for a rational exponent `e` and `w ≠ 0` is `‖w‖ ^ (-e)`. -/
private lemma workNormExpNegMulLog {e : ℚ} {w : ℂ} (hw : w ≠ 0) :
    ‖Complex.exp (-((e : ℚ) : ℂ) * Complex.log w)‖ = ‖w‖ ^ (-(e : ℝ)) := by
  rw [Complex.norm_exp, Real.rpow_def_of_pos (norm_pos_iff.2 hw)]
  congr 1
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im,
    Complex.log_re]
  ring

/-- The exponent `d e` of the profile ratio carried by a nonnegative slow exponent is the real number `d e`. -/
private lemma workPositivePower_cast (S : AdditiveASpec) (j : Fin S.slow.count)
    (hj : 0 ≤ S.slow.exponent j) :
    ((innerPositivePower S j : ℕ) : ℝ) =
      (additiveASlowDenominator S : ℝ) * ((S.slow.exponent j : ℚ) : ℝ) := by
  obtain ⟨k, hk⟩ := additiveASlowDenominator_dvd S j
  have hkey : S.slow.exponent j * (additiveASlowDenominator S : ℚ) =
      ((((S.slow.exponent j).num * (k : ℤ)) : ℤ) : ℚ) := by
    rw [hk]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  have hnn : 0 ≤ (S.slow.exponent j).num * (k : ℤ) :=
    mul_nonneg (Rat.num_nonneg.2 hj) (by positivity)
  have hN : ((innerPositivePower S j : ℕ) : ℤ) = (S.slow.exponent j).num * (k : ℤ) := by
    unfold innerPositivePower
    rw [hkey, Rat.num_intCast, Int.toNat_of_nonneg hnn]
  have hQ : ((innerPositivePower S j : ℕ) : ℚ) =
      S.slow.exponent j * (additiveASlowDenominator S : ℚ) := by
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

/-- The room of an exponent: `|e_j|` is at most the natural bound of the room data. -/
private lemma workExponent_abs_le (S : AdditiveASpec) (j : Fin S.slow.count) :
    |((S.slow.exponent j : ℚ) : ℝ)| ≤ (additiveARoomExponentBound (additiveARoomData S) : ℝ) := by
  have h1 : ⌈|((S.slow.exponent j : ℚ) : ℝ)|⌉₊ ≤ additiveARoomExponentBound (additiveARoomData S) :=
    Finset.single_le_sum (f := fun j : Fin S.slow.count => ⌈|((S.slow.exponent j : ℚ) : ℝ)|⌉₊)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  exact (Nat.le_ceil _).trans (by exact_mod_cast h1)

/-- The exponential of `-e L` times the exponential of `e L` is one. -/
private lemma workExpNegMul (e : ℚ) (L : ℂ) :
    Complex.exp (-((e : ℚ) : ℂ) * L) * Complex.exp (((e : ℚ) : ℂ) * L) = 1 := by
  rw [← Complex.exp_add, show -((e : ℚ) : ℂ) * L + ((e : ℚ) : ℂ) * L = 0 by ring, Complex.exp_zero]

/-- On the domain of the inner factors, for every admissible inner modulus, the inner point is a working point of the formal
rooms, its lateral formal arguments are `innerFormalArguments S z y`, and these lie in the formal room for every `‖z‖ < 8 r`
(the latter also off the domain), analytic in `(z, w)`.
Proof sketch: box with the formal radii as in `innerPoint_mem` (`A.formal.profileRadius > 8 P.profileRadius ≥ 8 m`,
`A.formal.parameterRadius > 8 P.parameterRadius`; the core fraction). Padding ball `ball q (padding/2 · ‖q‖)` in the polygon of `q₀`:
`padding < tilt` (`radial_room` at the real point `q₀`: the ball of radius `padding q₀` about `q₀` meets the obstacle line otherwise);
the distance from `q` to the obstacle boundary `im = obstacle q₀ - tilt |re|` is `≥ (im q + tilt |re q| - obstacle q₀)/√(1 + tilt²)
≥ (tilt/2) ‖q‖` (cases `im q ≥ 0` and `-(α₀ re q) < im q < 0`, `α₀ ≤ tilt/64`, `obstacle < tilt/4`, `q₀ < ‖q‖`), and to the outer edges
`≥ ‖q‖` (`‖q‖ < R₀`, `slope > 2`, `factor > 8`). Formal arguments: `lateralSlowProfiles` at `(q/2, q, a')` with the lateral logarithms
principal at `q` and `q/2` (`lateral_logarithm_eq_log`; `log q - log (q/2) = log 2`): positive `χ z^{d e} q^{-e} q^e = χ z^{d e}`, negative
`χ 2^{-e} 2^e = χ`, correction `2 δ / 2 = δ`. Room for `‖z‖ < 8 r`: `‖χ‖ (8 r)^{d e} ≤ ‖χ‖ (8 r)^{d E}`, below the formal profile radius by
the core fraction; analytic: polynomial in `z` and continuous linear in `w`. Source: `06-additive.tex:193–228,773–779`. -/
theorem innerPoint_working {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {θ₀ s₀ α₀ κ : ℝ}
    (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) (hs₀ : 1 ≤ s₀) (hα₀ : 0 < α₀)
    (hα₀t : α₀ ≤ L.geometry.tilt / 64) (hκ : 0 < κ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) (upper : Bool) :
    let d := additiveASlowDenominator S
    let r := additiveAChargeRadius d
    let room := additiveAChargeRoom C κ
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius))
    ∀ (R q₀ R₀ : ℝ) (q z : ℂ) (w : ComplexSpace a), InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
      InnerAdmissible L q q₀ R₀ → (R₀ ≤ 2 * R ∨ R₀ ≤ 4 * ‖q‖) →
        additiveAWorkingPoint L A.formal.profileRadius A.formal.parameterRadius upper q₀ R₀
            (innerPoint S q z (additiveAComplexBoundedCLM C w)) ∧
          lateralFormalArguments L.geometry S upper q₀ R₀ (innerPoint S q z (additiveAComplexBoundedCLM C w)) =
            innerFormalArguments S z (additiveAComplexBoundedCLM C w) := by
  intro d r room R q₀ R₀ q z w hz hw hadm hR
  obtain ⟨hmem0, hq_re, hhalf_re, hqR, -⟩ :=
    innerPoint_mem P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper false 0 R R q₀ R₀ q z w hz hw hadm hR
  obtain ⟨hI, hD, -⟩ := hmem0
  unfold InnerAdmissible at hadm
  obtain ⟨hthr, hq4, hqq₀, h4⟩ := hadm
  unfold InnerValid at hz
  obtain ⟨hqin, -, hzr, hzd⟩ := hz
  obtain ⟨-, hyq⟩ : θ₀ < q.re ∧ -(α₀ * q.re) < (if upper then q.im else -q.im) := hqin
  have hthr1 : 1 < L.geometry.threshold := L.geometry.threshold_large
  have hq0 : 0 < q₀ := by linarith
  have hqpos : 0 < ‖q‖ := by linarith
  have hqne : q ≠ 0 := norm_pos_iff.1 hqpos
  have hR0 : 0 < R₀ := by linarith
  -- the charge radius and the common denominator
  have hd1 : 1 ≤ d := additiveASlowDenominator_pos S
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hr_def : r = 16 * (d : ℝ) + 32 := rfl
  have hr32 : (32 : ℝ) ≤ r := by rw [hr_def]; linarith
  have hrpos : 0 < r := by linarith
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = (8 * r) ^ d := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hMdef]; exact one_le_pow₀ (by linarith)
  have hM256 : 256 ≤ M := by
    rw [hMdef]
    have h := le_self_pow₀ (show (1 : ℝ) ≤ 8 * r by linarith) (show d ≠ 0 by omega)
    linarith
  obtain ⟨E, hEdef⟩ : ∃ E : ℕ, E = additiveARoomExponentBound (additiveARoomData S) := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = M ^ E := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hKdef]; exact one_le_pow₀ hM1
  have hK0 : 0 ≤ K := by linarith
  have hEb : ∀ j : Fin S.slow.count, |((S.slow.exponent j : ℚ) : ℝ)| ≤ (E : ℝ) := fun j => by
    rw [hEdef]; exact workExponent_abs_le S j
  -- the core fraction gives `c' K ≤ 1 / 2000`
  have hcc' : c' ≤ passageFraction (additiveARoomData S) / (8 * r) ^ (d * (1 + E)) := by
    rw [hEdef]; exact hcc
  have hpF : passageFraction (additiveARoomData S) ≤ 1 / 2000 := by
    unfold passageFraction; exact min_le_left _ _
  have hQpos : 0 < (8 * r) ^ (d * (1 + E)) := by positivity
  have hcQ := (le_div_iff₀ hQpos).1 hcc'
  have hQ : (8 * r) ^ (d * (1 + E)) = K * M := by
    rw [hKdef, hMdef, pow_mul, add_comm, pow_succ]
  have hcK : c' * K ≤ 1 / 2000 := by
    have h1 : c' * K ≤ c' * (K * M) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hK0 hM1) hc'.le
    rw [hQ] at hcQ
    linarith
  have hc'small : c' ≤ 1 / 2000 := by
    have : c' ≤ c' * K := le_mul_of_one_le_right hc'.le hK1
    linarith
  -- the room radius `7/4 c' m`
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt :=
    ⟨_, rfl⟩
  have hm_pos : 0 < m := by
    rw [hmdef]
    exact lt_min (lt_min P.profileRadius_positive A.formal.fiberRadius_positive)
      L.geometry.tilt_positive
  have hm_P : m ≤ P.profileRadius := by
    rw [hmdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  -- the formal radii dominate the common radii by a factor of eight
  have hPL : 8 * P.profileRadius < A.formal.profileRadius := P.profile_inside
  have hPLp : 8 * P.parameterRadius < A.formal.parameterRadius := P.parameter_inside
  have hρ0 : 0 ≤ 7 / 4 * (c' * m) := by
    have := mul_nonneg hc'.le hm_pos.le
    linarith
  have hrK : 7 / 4 * (c' * m) * K < m := by
    have := mul_le_mul_of_nonneg_left hcK hm_pos.le
    linarith
  -- the bounded point of the charge room
  have hw' : additiveAComplexBoundedCLM C w ∈ additiveABoundedBox S
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius)) := hw.1
  rw [← hmdef] at hw'
  set y := additiveAComplexBoundedCLM C w with hydef
  simp only [additiveABoundedBox, Set.mem_ofPred_eq] at hw'
  obtain ⟨hδ, hχ, hv, hη⟩ := hw'
  have hχj : ∀ j : Fin S.slow.count, ‖y.2.1 j‖ < 7 / 4 * (c' * m) := fun j =>
    (norm_le_pi_norm y.2.1 j).trans_lt hχ
  -- the ratio bound `‖z‖^d R₀ ≤ M ‖q‖`
  have hzM : ‖z‖ ^ d * R₀ ≤ M * ‖q‖ := by
    rcases hR with h | h
    · have h1 : ‖z‖ ^ d * R₀ ≤ ‖z‖ ^ d * (2 * R) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      have h3 : 256 * ‖q‖ ≤ M * ‖q‖ := mul_le_mul_of_nonneg_right hM256 hqpos.le
      linarith
    · have h1 : ‖z‖ ^ d * R₀ ≤ ‖z‖ ^ d * (4 * ‖q‖) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      have h2 : ‖z‖ ^ d ≤ (2 * r) ^ d := pow_le_pow_left₀ (norm_nonneg z) (by linarith) d
      have h3 : ‖z‖ ^ d * (4 * ‖q‖) ≤ (2 * r) ^ d * (4 * ‖q‖) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      have h4' : 4 * (2 * r) ^ d ≤ (8 * r) ^ d := by
        have hfac : (8 * r) ^ d = 4 ^ d * (2 * r) ^ d := by
          rw [← mul_pow]; ring_nf
        have h4d : (4 : ℝ) ≤ 4 ^ d := by
          calc (4 : ℝ) = 4 ^ 1 := by norm_num
            _ ≤ 4 ^ d := pow_le_pow_right₀ (by norm_num) hd1
        rw [hfac]
        exact mul_le_mul_of_nonneg_right h4d (by positivity)
      have h5 : (4 * (2 * r) ^ d) * ‖q‖ ≤ (8 * r) ^ d * ‖q‖ :=
        mul_le_mul_of_nonneg_right h4' hqpos.le
      rw [hMdef]
      linarith
  -- profile box at the formal radius
  have hbox : ∀ i : Fin (S.slow.count + 1),
      ‖innerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension i) *
        (if 0 < additiveSlowWeight S.slow i then
          (((Real.rpow R₀ (additiveSlowWeight S.slow i : ℝ)) : ℝ) : ℂ) else 1)‖ < A.formal.profileRadius := by
    intro i
    induction i using Fin.addCases with
    | left j =>
      have hwj : additiveSlowWeight S.slow (Fin.castAdd 1 j) = S.slow.exponent j := by
        simp [additiveSlowWeight]
      have hamp : innerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 j)) =
          y.2.1 j * (if S.slow.exponent j < 0 then
            Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log 2)
          else z ^ innerPositivePower S j *
            Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q)) := by
        simp [innerAmplitudes]
      rw [hamp, hwj]
      rcases lt_or_ge (S.slow.exponent j) 0 with he | he
      · have hF : ¬ (0 < S.slow.exponent j) := not_lt.2 he.le
        have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [if_pos he, if_neg hF, mul_one, norm_mul,
          workNormExpNegMulLog (w := 2) two_ne_zero, h2]
        have hE2 : (2 : ℝ) ^ (-((S.slow.exponent j : ℚ) : ℝ)) ≤ K := by
          have h1 : (2 : ℝ) ^ (-((S.slow.exponent j : ℚ) : ℝ)) ≤ (2 : ℝ) ^ (E : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by linarith [neg_le_abs ((S.slow.exponent j : ℚ) : ℝ), hEb j])
          rw [Real.rpow_natCast] at h1
          have h2' : (2 : ℝ) ^ E ≤ M ^ E := pow_le_pow_left₀ (by norm_num) (by linarith) E
          rw [hKdef]
          linarith
        have hχK : ‖y.2.1 j‖ * (2 : ℝ) ^ (-((S.slow.exponent j : ℚ) : ℝ)) ≤
            7 / 4 * (c' * m) * K :=
          mul_le_mul (hχj j).le hE2 (by positivity) hρ0
        linarith [A.formal.profileRadius_positive]
      · have hnn : ¬ (S.slow.exponent j < 0) := not_lt.2 he
        have he' : (0 : ℝ) ≤ ((S.slow.exponent j : ℚ) : ℝ) := Rat.cast_nonneg.2 he
        have hF : (if 0 < S.slow.exponent j then
              ((Real.rpow R₀ ((S.slow.exponent j : ℚ) : ℝ) : ℝ) : ℂ) else 1) =
            ((Real.rpow R₀ ((S.slow.exponent j : ℚ) : ℝ) : ℝ) : ℂ) := by
          rcases he.eq_or_lt with h0 | hpos
          · rw [← h0]; simp
          · rw [if_pos hpos]
        set Aq := z ^ innerPositivePower S j *
          Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q) with hAq
        have hFnn : (0 : ℝ) ≤ Real.rpow R₀ ((S.slow.exponent j : ℚ) : ℝ) := Real.rpow_nonneg hR0.le _
        rw [if_neg hnn, hF, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hFnn]
        have hslot := workSlot_norm_le (z := z) (q := q) (N := innerPositivePower S j) (d := d)
          (R := R₀) (M := M) (e := S.slow.exponent j) hqne hR0 he'
          (workPositivePower_cast S j he) hzM
        have hMe : M ^ ((S.slow.exponent j : ℚ) : ℝ) ≤ K := by
          have hEj : ((S.slow.exponent j : ℚ) : ℝ) ≤ (E : ℝ) := (le_abs_self _).trans (hEb j)
          rw [hKdef, ← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hM1 hEj
        have hprod : ‖Aq‖ * Real.rpow R₀ ((S.slow.exponent j : ℚ) : ℝ) ≤ K := hslot.trans hMe
        have hmul : ‖y.2.1 j‖ * (‖Aq‖ * Real.rpow R₀ ((S.slow.exponent j : ℚ) : ℝ)) ≤
            7 / 4 * (c' * m) * K :=
          mul_le_mul (hχj j).le hprod (by positivity) hρ0
        rw [mul_assoc]
        linarith [A.formal.profileRadius_positive]
    | right k =>
      obtain rfl : k = 0 := Subsingleton.elim _ _
      have hw_last : additiveSlowWeight S.slow (Fin.natAdd S.slow.count 0) = -1 := by
        simp [additiveSlowWeight]
      have hamp : innerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension
          (Fin.natAdd S.slow.count 0)) = 2 * y.1 := by
        simp [innerAmplitudes]
      rw [hamp, hw_last, if_neg (by norm_num), mul_one, norm_mul]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2]
      have hρle : 7 / 4 * (c' * m) ≤ 7 / 4 * (c' * m) * K := le_mul_of_one_le_right hρ0 hK1
      linarith [A.formal.profileRadius_positive]
  have hprof : ‖(fun i : Fin (S.slow.count + 1) => innerAmplitudes S q z y
      (Fin.castAdd S.ordinaryDimension i) *
        (if 0 < additiveSlowWeight S.slow i then
          (((Real.rpow R₀ (additiveSlowWeight S.slow i : ℝ)) : ℝ) : ℂ) else 1))‖ <
        A.formal.profileRadius :=
    (pi_norm_lt_iff A.formal.profileRadius_positive).2 hbox
  have hpar_eq : (fun i : Fin S.ordinaryDimension =>
      innerAmplitudes S q z y (Fin.natAdd (S.slow.count + 1) i)) = y.2.2.2 := by
    funext i
    simp [innerAmplitudes]
  have hpar : ‖(fun i : Fin S.ordinaryDimension =>
      innerAmplitudes S q z y (Fin.natAdd (S.slow.count + 1) i)) -
        complexify S.parameterCenter‖ < A.formal.parameterRadius := by
    rw [hpar_eq]
    have hc1 : c' * P.parameterRadius ≤ P.parameterRadius :=
      mul_le_of_le_one_left P.parameterRadius_positive.le (by linarith)
    linarith [P.parameterRadius_positive]
  have hbox_mem : innerAmplitudes S q z y ∈ radialProfileBox S.slow (complexify S.parameterCenter)
      A.formal.profileRadius A.formal.parameterRadius R₀ := by
    unfold radialProfileBox
    rw [Set.mem_ofPred_eq]
    exact ⟨hprof, hpar⟩
  -- the working point: the padding ball lies in the polygon of `q₀`
  have hpad : L.geometry.padding ≤ L.geometry.tilt := workPadding_le L.geometry upper hthr h4
  have hball : Metric.ball q (L.geometry.padding / 2 * ‖q‖) ⊆
      additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt q₀ R₀ upper :=
    workBall_polygon L.geometry upper hq0 hqq₀ hqR hq_re hα₀ hα₀t hyq hpad
  have hqsub : 0 < L.geometry.padding / 2 * ‖q‖ :=
    mul_pos (half_pos L.geometry.padding_positive) hqpos
  have hqpoly : q ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
      L.geometry.tilt q₀ R₀ upper :=
    hball (Metric.mem_ball_self hqsub)
  have hwork : additiveAWorkingPoint L A.formal.profileRadius A.formal.parameterRadius upper q₀ R₀
      (innerPoint S q z y) := by
    unfold additiveAWorkingPoint
    refine ⟨?_, hqpoly, hball⟩
    unfold additiveAParameterDomain innerPoint
    rw [Set.mem_ofPred_eq]
    exact ⟨hI, hD, hbox_mem⟩
  -- the lateral logarithms at the inner clocks are principal
  have hhalfpoly : q / 2 ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
      L.geometry.tilt q₀ R₀ upper := by
    obtain ⟨h, -, -⟩ := hI
    exact h
  have hL : L.geometry.logarithm upper q₀ R₀ q = Complex.log q :=
    lateral_logarithm_eq_log L.geometry upper hthr h4 hqpoly (Or.inl hq_re)
  have hLh : L.geometry.logarithm upper q₀ R₀ (q / 2) = Complex.log (q / 2) :=
    lateral_logarithm_eq_log L.geometry upper hthr h4 hhalfpoly (Or.inl hhalf_re)
  have hl2 : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
    have h := Complex.ofReal_log (x := 2) (by norm_num)
    rw [Complex.ofReal_ofNat] at h
    exact h.symm
  have hlog2 : Complex.log (q / 2) = Complex.log q - Complex.log 2 := by
    have h : q / 2 = (((2 : ℝ)⁻¹ : ℝ) : ℂ) * q := by push_cast; ring
    rw [h, Complex.log_ofReal_mul (by norm_num) hqne, Real.log_inv, Complex.ofReal_neg, hl2]
    ring
  have hformal : lateralFormalArguments L.geometry S upper q₀ R₀ (innerPoint S q z y) =
      innerFormalArguments S z y := by
    have hprof_eq : lateralSlowProfiles L.geometry S.slow upper q₀ R₀
        (q / 2, q, innerAmplitudes S q z y) =
        Fin.append (fun j : Fin S.slow.count => y.2.1 j *
          (if S.slow.exponent j < 0 then 1 else z ^ innerPositivePower S j))
          (fun _ : Fin 1 => y.1) := by
      funext i
      induction i using Fin.addCases with
      | left j =>
        have hamp : innerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 j)) =
            y.2.1 j * (if S.slow.exponent j < 0 then
              Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log 2)
            else z ^ innerPositivePower S j *
              Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q)) := by
          simp [innerAmplitudes]
        have hwj : additiveSlowWeight S.slow (Fin.castAdd 1 j) = S.slow.exponent j := by
          simp [additiveSlowWeight]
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
            linear_combination (y.2.1 j * z ^ innerPositivePower S j) *
              workExpNegMul (S.slow.exponent j) (Complex.log q)
          · rw [← h0]
            simp
      | right k =>
        obtain rfl : k = 0 := Subsingleton.elim _ _
        have hamp : innerAmplitudes S q z y
            (Fin.castAdd S.ordinaryDimension (Fin.natAdd S.slow.count 0)) = 2 * y.1 := by
          simp [innerAmplitudes]
        have hw_last : additiveSlowWeight S.slow (Fin.natAdd S.slow.count 0) = -1 := by
          simp [additiveSlowWeight]
        simp only [lateralSlowProfiles, Fin.append_right]
        rw [hamp, hw_last, hL, hLh, hlog2]
        have hn : ¬ (0 < (-1 : ℚ)) := by norm_num
        simp only [hn, ↓reduceIte]
        have h2 : Complex.log q - (Complex.log q - Complex.log 2) = Complex.log 2 := by ring
        rw [h2]
        push_cast
        rw [neg_one_mul, Complex.exp_neg, Complex.exp_log (show (2 : ℂ) ≠ 0 by norm_num)]
        ring
    have hord : (fun i : Fin S.ordinaryDimension =>
        innerAmplitudes S q z y (Fin.natAdd (S.slow.count + 1) i)) = y.2.2.2 := by
      funext i
      simp [innerAmplitudes]
    simp only [lateralFormalArguments, innerFormalArguments, innerPoint]
    rw [hprof_eq, hord]
  exact ⟨hwork, hformal⟩

end Hilbert16.AdditiveA
