import Hilbert16.AdditiveA.ChargeBaseDefs
import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.AdditiveA.PassageExistence
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveA.PassageRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.FormalRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Split
import Hilbert16.AdditiveA.Pending.ParametersBox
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
/-! # The segment from the anchor to the outer endpoint -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The core fraction is at most `1 / 2000`. -/
private lemma core_fraction_le (D : AdditiveARoomData) :
    additiveAChargeCoreFraction D ≤ 1 / 2000 := by
  unfold additiveAChargeCoreFraction additiveAChargeFraction
  have h1 : passageFraction D ≤ 1 / 2000 := by unfold passageFraction; exact min_le_left _ _
  have h0 : 0 < passageFraction D := passageFraction_pos D
  have hr : 1 ≤ 8 * additiveAChargeRadius (additiveARoomDenominator D) := by
    unfold additiveAChargeRadius; have := Nat.cast_nonneg (α := ℝ) (additiveARoomDenominator D)
    nlinarith
  have hpow : 1 ≤ (8 * additiveAChargeRadius (additiveARoomDenominator D)) ^
      (additiveARoomDenominator D * (1 + additiveARoomExponentBound D)) := one_le_pow₀ hr
  calc passageFraction D / _ ≤ passageFraction D := div_le_self h0.le hpow
    _ ≤ 1 / 2000 := h1

/-- The sigma coordinate `(if upper then im else -im)` is `1`-Lipschitz for the norm. -/
private lemma sigma_sub_le (upper : Bool) (z w : ℂ) :
    |(if upper then z.im else -z.im) - (if upper then w.im else -w.im)| ≤ ‖z - w‖ := by
  have h := Complex.abs_im_le_norm (z - w)
  rw [Complex.sub_im] at h
  cases upper
  · show |-z.im - -w.im| ≤ ‖z - w‖
    rw [show -z.im - -w.im = -(z.im - w.im) by ring, abs_neg]
    exact h
  · show |z.im - w.im| ≤ ‖z - w‖
    exact h

private lemma margin_real {a s X t o K : ℝ} (ha : 0 < a) (hs : -((t / 64) * a) < s)
    (hX : a ^ 2 + s ^ 2 = X ^ 2) (hX0 : 0 < X) (ht0 : 0 < t) (ht : t < 1 / 8)
    (hoK : o * K ≤ t / 4 * X) : 5 / 8 * t * X ≤ s + t * a - o * K := by
  rcases le_or_gt 0 s with hs0 | hs0
  · have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have hsq : (t * X) ^ 2 ≤ (s + t * a) ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr ht2),
        mul_nonneg (mul_nonneg ht0.le ha.le) hs0]
    have hnn : 0 ≤ s + t * a := by nlinarith [mul_pos ht0 ha]
    have h1 : t * X ≤ s + t * a := by
      by_contra hlt
      push_neg at hlt
      nlinarith [mul_self_lt_mul_self hnn hlt]
    nlinarith [mul_nonneg ht0.le hX0.le]
  · have hsq : s ^ 2 < (t / 64 * a) ^ 2 := by nlinarith
    have ht2 : t ^ 2 < 1 / 64 := by nlinarith
    have ha2 : (49 / 50 * X) ^ 2 ≤ a ^ 2 := by
      have : X ^ 2 < 10001 / 10000 * a ^ 2 := by
        nlinarith [mul_pos (by positivity : (0 : ℝ) < a ^ 2) (by positivity : (0 : ℝ) < 1)]
      nlinarith
    have ha' : 49 / 50 * X ≤ a := by
      nlinarith [sq_nonneg (a - 49 / 50 * X)]
    have htaX : 49 / 50 * (t * X) ≤ t * a := by nlinarith
    nlinarith [mul_nonneg ht0.le hX0.le]

private lemma inner_polygon (factor slope obstacle tilt : ℝ) (upper : Bool) {q : ℂ} {K N : ℝ}
    (hfac : 8 < factor) (hslope : 2 < slope) (ht0 : 0 < tilt) (ht : tilt < 1 / 8)
    (_ho : 0 < obstacle) (ho' : obstacle < tilt / 4) (hqre : 0 < q.re)
    (hK : K = ‖q‖) (hKN : 3 * K < N) (hN : 0 < N)
    (hsec : -((tilt / 64) * q.re) < (if upper then q.im else -q.im)) :
    q ∈ additivePolygon factor slope obstacle tilt K (2 * N) upper := by
  have hK0 : 0 < K := by
    have : 0 ≤ K := by rw [hK]; exact norm_nonneg _
    linarith [Complex.re_le_norm q]
  have hre_le : q.re ≤ K := by rw [hK]; exact Complex.re_le_norm q
  have hab : |q.im| ≤ K := by rw [hK]; exact Complex.abs_im_le_norm q
  have hX : q.re ^ 2 + (if upper then q.im else -q.im) ^ 2 = K ^ 2 := by
    have hsq : ‖q‖ ^ 2 = q.re ^ 2 + q.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [hK, hsq]
    cases upper <;> simp
  have hoK : obstacle * K ≤ tilt / 4 * K := mul_le_mul_of_nonneg_right ho'.le hK0.le
  have hmarg := margin_real hqre hsec hX hK0 ht0 ht hoK
  have hsigma : obstacle * K - tilt * |q.re| < (if upper then q.im else -q.im) := by
    rw [abs_of_pos hqre]
    nlinarith [mul_pos ht0 hK0]
  have hD : 0 < factor * (2 * N) - q.re := by nlinarith
  have hD2 : 2 * (factor * (2 * N) - q.re) < slope * (factor * (2 * N) - q.re) := by
    nlinarith
  refine ⟨by nlinarith, by nlinarith, ?_, hsigma⟩
  rw [abs_of_pos hqre]
  have hab' : |q.im| < N := by linarith
  nlinarith

private lemma sigma_big {a s N t : ℝ} (ha : 0 < a) (hasmall : a ≤ t * N / 30) (ht0 : 0 < t)
    (ht : t < 1 / 8) (hN : 0 < N) (hs : -(t / 64 * a) < s) (hX : a ^ 2 + s ^ 2 = N ^ 2) :
    N / 2 ≤ s := by
  have hN240 : a ≤ N / 240 := by
    have := mul_le_mul_of_nonneg_right ht.le hN.le
    linarith
  have hsmall : t / 64 * a ≤ N / 100000 := by
    have h1 : t / 64 * a ≤ t / 64 * (N / 240) := mul_le_mul_of_nonneg_left hN240 (by positivity)
    have h2 := mul_le_mul_of_nonneg_right ht.le hN.le
    linarith
  have hs_gt : -(N / 100000) < s := by linarith
  have ha2 : a ^ 2 ≤ (N / 240) ^ 2 := pow_le_pow_left₀ ha.le hN240 2
  have hpos : 0 < s := by
    by_contra h
    push_neg at h
    have hsq : s ^ 2 < (N / 100000) ^ 2 := sq_lt_sq' hs_gt (by linarith)
    nlinarith
  by_contra hsm
  push_neg at hsm
  have hsq : s ^ 2 < (N / 2) ^ 2 := sq_lt_sq' (by linarith) hsm
  nlinarith

private lemma padding_le_tilt (G : AdditiveLateralGeometry) (upper : Bool) {K R : ℝ}
    (hK : G.threshold < K) (hR : 4 * K < R) : G.padding ≤ G.tilt - G.obstacle := by
  by_contra hcon
  push_neg at hcon
  have _hK1 : 1 < K := lt_trans G.threshold_large hK
  have hK0 : 0 < K := by linarith
  have hmem : K ∈ Icc K R := ⟨le_rfl, by linarith⟩
  have hball := (G.radial_room upper K R K hK hR hmem).2
  have hc0 : 0 < (G.tilt - G.obstacle) * K := by
    have : G.obstacle < G.tilt := lt_trans G.obstacle_small (by linarith [G.tilt_positive])
    exact mul_pos (by linarith) hK0
  set c := (G.tilt - G.obstacle) * K with hc
  set z : ℂ := ⟨K, if upper then -c else c⟩ with hz
  have hdist : z ∈ Metric.ball ((K : ℝ) : ℂ) (G.padding * |K|) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hzK : z - ((K : ℝ) : ℂ) = (((if upper then -c else c) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [z]
    rw [hzK, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hK0]
    have hcK : c < G.padding * K := mul_lt_mul_of_pos_right hcon hK0
    cases upper <;> simp [abs_neg, abs_of_pos hc0, hcK]
  have hz2 := hball hdist
  have hobs := hz2.2.2.2
  have hre : |z.re| = K := by simp [z, abs_of_pos hK0]
  have hσ : (if upper then z.im else -z.im) = -c := by
    cases upper <;> simp [z]
  rw [hre, hσ] at hobs
  have : -c = G.obstacle * K - G.tilt * K := by
    rw [hc]
    ring
  rw [this] at hobs
  linarith

private lemma margin_budget {t N D : ℝ} (ht0 : 0 < t) (ht : t < 1 / 8) (hN : 0 < N) (hD0 : 0 ≤ D)
    (hD : D ≤ t * N / 30) : (1 + t) * (t / 2 * (N + D)) ≤ 5 / 8 * t * N - (1 + t) * D := by
  have h1 : t * D ≤ t * (t * N / 30) := mul_le_mul_of_nonneg_left hD ht0.le
  have h2 : t * N * t ≤ t * N / 8 := by nlinarith [mul_pos ht0 hN]
  nlinarith [mul_pos ht0 hN, mul_nonneg ht0.le hD0]

private lemma ball_polygon_segment (factor slope obstacle tilt ρ : ℝ) (upper : Bool) {K N : ℝ} {W : ℂ}
    (hfac : 8 < factor) (hslope : 2 < slope) (hN : 0 < N) (ht0 : 0 < tilt) (_hρ : 0 ≤ ρ)
    (hWρ : ‖W‖ + ρ ≤ 10 * N)
    (hmarg : (1 + tilt) * ρ ≤ (if upper then W.im else -W.im) + tilt * |W.re| - obstacle * K) :
    Metric.ball W ρ ⊆ additivePolygon factor slope obstacle tilt K (2 * N) upper := by
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hzW : ‖z‖ ≤ ‖W‖ + ‖z - W‖ := by
    calc ‖z‖ = ‖W + (z - W)‖ := by ring_nf
      _ ≤ ‖W‖ + ‖z - W‖ := norm_add_le _ _
  have hzN : ‖z‖ < 10 * N := by linarith
  have hre1 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have him1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  have hσ := abs_le.mp (sigma_sub_le upper z W)
  have hWre : |W.re| - |z.re| ≤ ‖z - W‖ := by
    have h := abs_sub_abs_le_abs_sub W.re z.re
    have h' := Complex.abs_re_le_norm (z - W)
    rw [Complex.sub_re] at h'
    linarith [abs_sub_comm W.re z.re]
  have h5 : tilt * |W.re| - tilt * |z.re| ≤ tilt * ‖z - W‖ := by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left hWre ht0.le
  have h6 : (1 + tilt) * ‖z - W‖ < (1 + tilt) * ρ := mul_lt_mul_of_pos_left hz (by linarith)
  have hzre1 : -|z.re| ≤ z.re := neg_abs_le z.re
  have hzre2 : z.re ≤ |z.re| := le_abs_self z.re
  have hzim1 : -|z.im| ≤ z.im := neg_abs_le z.im
  have hzim2 : z.im ≤ |z.im| := le_abs_self z.im
  refine ⟨by nlinarith, by nlinarith, ?_, ?_⟩
  · have hD : 0 < factor * (2 * N) - |z.re| := by nlinarith
    have hD2 : 2 * (factor * (2 * N) - |z.re|) < slope * (factor * (2 * N) - |z.re|) := by
      nlinarith
    nlinarith
  · nlinarith

private lemma norm_exp_mul_sub (e : ℚ) {z Q : ℂ} (hz : z ≠ 0) (hQ : Q ≠ 0) :
    ‖Complex.exp (((e : ℚ) : ℂ) * (Complex.log z - Complex.log Q))‖ =
      (‖z‖ / ‖Q‖) ^ (e : ℝ) := by
  rw [Complex.norm_exp]
  have hre : (((e : ℚ) : ℂ) * (Complex.log z - Complex.log Q)).re =
      (e : ℝ) * (Real.log ‖z‖ - Real.log ‖Q‖) := by
    simp [Complex.mul_re, Complex.log_re, Complex.sub_re, Complex.ratCast_re, Complex.ratCast_im]
  have hzQ : 0 < ‖z‖ / ‖Q‖ := div_pos (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hQ)
  rw [hre, ← Real.log_div (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hQ), mul_comm]
  exact (Real.rpow_def_of_pos hzQ (e : ℝ)).symm

private lemma two_pow_le (S : AdditiveASpec) (j : Fin S.slow.count) :
    (2 : ℝ) ^ ((S.slow.exponent j : ℚ) : ℝ) ≤
      (8 * additiveAChargeRadius (additiveARoomDenominator (additiveARoomData S))) ^
        (additiveARoomDenominator (additiveARoomData S) *
          (1 + additiveARoomExponentBound (additiveARoomData S))) := by
  set E := additiveARoomExponentBound (additiveARoomData S) with hEdef
  set d := additiveARoomDenominator (additiveARoomData S) with hddef
  have hd1 : 1 ≤ d := by
    have : d = additiveASlowDenominator S := rfl
    rw [this]
    exact additiveASlowDenominator_pos S
  have hE : ((S.slow.exponent j : ℚ) : ℝ) ≤ (E : ℝ) := by
    have hsum : ⌈|((S.slow.exponent j : ℚ) : ℝ)|⌉₊ ≤ E := by
      rw [hEdef]
      unfold additiveARoomExponentBound
      exact Finset.single_le_sum (f := fun i : Fin (additiveARoomData S).slow.count =>
        ⌈|(((additiveARoomData S).slow.exponent i : ℚ) : ℝ)|⌉₊)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h1 : ((S.slow.exponent j : ℚ) : ℝ) ≤ |((S.slow.exponent j : ℚ) : ℝ)| := le_abs_self _
    have h2 : |((S.slow.exponent j : ℚ) : ℝ)| ≤ (⌈|((S.slow.exponent j : ℚ) : ℝ)|⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h3 : (⌈|((S.slow.exponent j : ℚ) : ℝ)|⌉₊ : ℝ) ≤ (E : ℝ) := by exact_mod_cast hsum
    linarith
  have h2 : (2 : ℝ) ^ ((S.slow.exponent j : ℚ) : ℝ) ≤ (2 : ℝ) ^ (E : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hE
  rw [Real.rpow_natCast] at h2
  have hk : E ≤ d * (1 + E) := by nlinarith
  have hr : (2 : ℝ) ≤ 8 * additiveAChargeRadius d := by
    unfold additiveAChargeRadius
    have := Nat.cast_nonneg (α := ℝ) d
    nlinarith
  calc (2 : ℝ) ^ ((S.slow.exponent j : ℚ) : ℝ) ≤ (2 : ℝ) ^ E := h2
    _ ≤ (2 : ℝ) ^ (d * (1 + E)) := pow_le_pow_right₀ (by norm_num) hk
    _ ≤ (8 * additiveAChargeRadius d) ^ (d * (1 + E)) :=
        pow_le_pow_left₀ (by norm_num) hr _

private lemma rpow_le_charge_power (S : AdditiveASpec) (j : Fin S.slow.count) {b : ℝ}
    (hb0 : 0 ≤ b) (hb : b ≤ 16) :
    b ^ |((S.slow.exponent j : ℚ) : ℝ)| ≤
      (8 * additiveAChargeRadius (additiveARoomDenominator (additiveARoomData S))) ^
        (additiveARoomDenominator (additiveARoomData S) *
          (1 + additiveARoomExponentBound (additiveARoomData S))) := by
  set E := additiveARoomExponentBound (additiveARoomData S) with hEdef
  set d := additiveARoomDenominator (additiveARoomData S) with hddef
  have hd1 : 1 ≤ d := by
    have : d = additiveASlowDenominator S := rfl
    rw [this]
    exact additiveASlowDenominator_pos S
  have hE : |((S.slow.exponent j : ℚ) : ℝ)| ≤ (E : ℝ) := by
    have hsum : ⌈|((S.slow.exponent j : ℚ) : ℝ)|⌉₊ ≤ E := by
      rw [hEdef]
      unfold additiveARoomExponentBound
      exact Finset.single_le_sum (f := fun i : Fin (additiveARoomData S).slow.count =>
        ⌈|(((additiveARoomData S).slow.exponent i : ℚ) : ℝ)|⌉₊)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : |((S.slow.exponent j : ℚ) : ℝ)| ≤ (⌈|((S.slow.exponent j : ℚ) : ℝ)|⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h3 : (⌈|((S.slow.exponent j : ℚ) : ℝ)|⌉₊ : ℝ) ≤ (E : ℝ) := by exact_mod_cast hsum
    linarith
  have hr : (16 : ℝ) ≤ 8 * additiveAChargeRadius d := by
    unfold additiveAChargeRadius
    have := Nat.cast_nonneg (α := ℝ) d
    nlinarith
  have hr1 : (1 : ℝ) ≤ 8 * additiveAChargeRadius d := by linarith
  have h1 : b ^ |((S.slow.exponent j : ℚ) : ℝ)| ≤ (8 * additiveAChargeRadius d) ^ |((S.slow.exponent j : ℚ) : ℝ)| := by
    rcases eq_or_lt_of_le hb0 with rfl | hb_pos
    · by_cases he0 : |((S.slow.exponent j : ℚ) : ℝ)| = 0
      · rw [he0, Real.rpow_zero, Real.rpow_zero]
      · rw [Real.zero_rpow he0]
        positivity
    · exact Real.rpow_le_rpow hb_pos.le (by linarith) (abs_nonneg _)
  have h2 : (8 * additiveAChargeRadius d) ^ |((S.slow.exponent j : ℚ) : ℝ)| ≤
      (8 * additiveAChargeRadius d) ^ (E : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hr1 hE
  rw [Real.rpow_natCast] at h2
  have hk : E ≤ d * (1 + E) := by nlinarith
  calc b ^ |((S.slow.exponent j : ℚ) : ℝ)| ≤ (8 * additiveAChargeRadius d) ^ |((S.slow.exponent j : ℚ) : ℝ)| := h1
    _ ≤ (8 * additiveAChargeRadius d) ^ E := h2
    _ ≤ (8 * additiveAChargeRadius d) ^ (d * (1 + E)) :=
        pow_le_pow_right₀ hr1 hk

private lemma amp_bound {c P A F t m s : ℝ} (hc : 0 < c) (_hc2 : c ≤ 1 / 2000) (hP : 0 < P)
    (hPA : 8 * P < A) (_ht : 0 < t) (hv : m < 7 / 4 * (c * min (min P F) t))
    (_hm : 0 ≤ m) (hs : 0 ≤ s) (hcs : c * s ≤ 1 / 2000) : m * s < A := by
  have hmin : min (min P F) t ≤ P := le_trans (min_le_left _ _) (min_le_left _ _)
  have h1 : m ≤ 7 / 4 * c * P := by
    have := mul_le_mul_of_nonneg_left hmin hc.le
    nlinarith
  have h2 : m * s ≤ 7 / 4 * c * P * s := mul_le_mul_of_nonneg_right h1 hs
  have _hA0 : 0 < A := by linarith
  have _h3 : P * (c * s) ≤ A / 8 * (c * s) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hc.le hs)
  nlinarith

private lemma profile_slot_norm (e : ℚ) (he : e ≠ 0) (Q : ℂ) (hQ : Q ≠ 0) :
    ‖(if e < 0 then (1 : ℂ) else Complex.exp (-((e : ℚ) : ℂ) * Complex.log Q)) *
      (if 0 < e then ((Real.rpow (2 * ‖Q‖) (e : ℝ) : ℝ) : ℂ) else 1)‖ =
      if 0 < e then (2 : ℝ) ^ (e : ℝ) else 1 := by
  rcases lt_or_gt_of_ne he with hneg | hpos
  · have hpos' : ¬ (0 < e) := not_lt.mpr hneg.le
    simp [hneg, hpos']
  · have hnn : ¬ (e < 0) := not_lt.mpr hpos.le
    have hN : 0 < ‖Q‖ := norm_pos_iff.mpr hQ
    show ‖(if e < 0 then (1 : ℂ) else Complex.exp (-((e : ℚ) : ℂ) * Complex.log Q)) *
      (if 0 < e then ((((2 * ‖Q‖) ^ (e : ℝ)) : ℝ) : ℂ) else 1)‖ = _
    simp only [hnn, hpos, if_true, if_false, one_mul, mul_one]
    rw [norm_mul, Complex.norm_exp]
    have hre : (-((e : ℚ) : ℂ) * Complex.log Q).re = -(e : ℝ) * Real.log ‖Q‖ := by
      simp [Complex.mul_re, Complex.log_re, Complex.ratCast_re, Complex.ratCast_im]
    rw [hre, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2 * ‖Q‖),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.log_mul (by norm_num) hN.ne',
      ← Real.exp_add]
    congr 1
    ring

private lemma radial_box_mem (S : AdditiveASpec) {Q δ : ℂ} (hQ : Q ≠ 0) (χ : ComplexSpace S.slow.count)
    (η : ComplexSpace S.ordinaryDimension) (pR pAR : ℝ) (hpR : 0 < pR)
    (hδ : ‖δ‖ < pR)
    (hχ : ∀ j : Fin S.slow.count,
      ‖χ j‖ * (if 0 < S.slow.exponent j then (2 : ℝ) ^ ((S.slow.exponent j : ℚ) : ℝ) else 1) < pR)
    (hη : ‖η - complexify S.parameterCenter‖ < pAR) :
    passageParameters S Q δ χ η ∈ radialProfileBox S.slow (complexify S.parameterCenter)
      pR pAR (2 * ‖Q‖) := by
  refine ⟨?_, ?_⟩
  · apply (pi_norm_lt_iff hpR).mpr
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hl : Fin.last S.slow.count = Fin.natAdd S.slow.count 0 := rfl
      have hval : passageParameters S Q δ χ η (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = δ := by
        simp [passageParameters, Fin.append_left, Fin.append_right, hl]
      have hw : additiveSlowWeight S.slow (Fin.last S.slow.count) = -1 := by
        simp [additiveSlowWeight, hl]
      show ‖passageParameters S Q δ χ η (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) *
        (if 0 < additiveSlowWeight S.slow (Fin.last S.slow.count) then
          ((Real.rpow (2 * ‖Q‖) (additiveSlowWeight S.slow (Fin.last S.slow.count) : ℝ) : ℝ) : ℂ)
          else 1)‖ < pR
      rw [hval, hw]
      have hneg : ¬ (0 < (-1 : ℚ)) := by norm_num
      simp only [hneg, if_false, mul_one]
      exact hδ
    · have hw : additiveSlowWeight S.slow (Fin.castAdd 1 j) = S.slow.exponent j := by
        simp [additiveSlowWeight]
      have hval : passageParameters S Q δ χ η (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 j)) =
          χ j * (if S.slow.exponent j < 0 then (1 : ℂ) else
            Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log Q)) := by
        simp [passageParameters, Fin.append_left]
      show ‖passageParameters S Q δ χ η (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 j)) *
        (if 0 < additiveSlowWeight S.slow (Fin.castAdd 1 j) then
          ((Real.rpow (2 * ‖Q‖) (additiveSlowWeight S.slow (Fin.castAdd 1 j) : ℝ) : ℝ) : ℂ)
          else 1)‖ < pR
      rw [hval, hw, mul_assoc, norm_mul, profile_slot_norm _ (S.slow.nonzero j) Q hQ]
      exact hχ j
  · have hfun : (fun i : Fin S.ordinaryDimension =>
        passageParameters S Q δ χ η (Fin.natAdd (S.slow.count + 1) i)) = η := by
      funext i
      simp [passageParameters, Fin.append_right]
    show ‖(fun i : Fin S.ordinaryDimension =>
        passageParameters S Q δ χ η (Fin.natAdd (S.slow.count + 1) i)) -
        complexify S.parameterCenter‖ < pAR
    rw [hfun]
    exact hη


private lemma segment_margin {tilt obstacle padding R : ℝ} {q W : ℂ} {upper : Bool} (t : ℝ)
    (ht_icc : t ∈ Icc (0 : ℝ) 1) (ht0 : 0 < tilt) (ht : tilt < 1 / 8)
    (ho0 : 0 < obstacle) (ho : obstacle ≤ tilt / 4) (hp0 : 0 ≤ padding) (hp : padding ≤ tilt - obstacle)
    (hR : 0 ≤ R) (hqR : ‖q‖ ≤ 2 * R)
    (hmargW : (1 + tilt) * (padding / 2 * ‖W‖) ≤
      (if upper then W.im else -W.im) + tilt * W.re - obstacle * ‖q‖) :
    let z := (R : ℂ) + (t : ℂ) * (W - R)
    (1 + tilt) * (padding / 2 * ‖z‖) ≤
      (if upper then z.im else -z.im) + tilt * |z.re| - obstacle * ‖q‖ := by
  intro z
  have hzre : z.re = (1 - t) * R + t * W.re := by
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.sub_im, sub_zero, Complex.sub_re]
    ring
  have hzim : z.im = t * W.im := by
    simp only [z, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
      Complex.ofReal_re, Complex.sub_re, Complex.sub_im]
    ring
  have hσz : (if upper then z.im else -z.im) = t * (if upper then W.im else -W.im) := by
    cases upper <;> simp [hzim]
  have hzre_le : (1 - t) * R + t * W.re ≤ |z.re| := by
    rw [← hzre]
    exact le_abs_self _
  have hznorm : ‖z‖ ≤ (1 - t) * R + t * ‖W‖ := by
    have h1 : z = ((1 - t : ℝ) : ℂ) * (R : ℂ) + (t : ℂ) * W := by
      apply Complex.ext <;> simp [z, hzre, hzim] <;> ring
    rw [h1]
    have h2 := norm_add_le (((1 - t : ℝ) : ℂ) * (R : ℂ)) ((t : ℂ) * W)
    have ht_norm : ‖((t : ℝ) : ℂ)‖ = t := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht_icc.1]
    have h1t_norm : ‖((1 - t : ℝ) : ℂ)‖ = 1 - t := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht_icc.2])]
    have hR_norm : ‖(R : ℂ)‖ = R := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR]
    rw [norm_mul, norm_mul, ht_norm, h1t_norm, hR_norm] at h2
    exact h2
  have h_coeff : (1 + tilt) * ((tilt - obstacle) / 2) ≤ tilt - 2 * obstacle := by
    have _h1 : (3 - tilt) * obstacle ≤ (3 - tilt) * (tilt / 4) :=
      mul_le_mul_of_nonneg_left ho (by linarith)
    have _h2 : 3 * tilt ≤ 1 := by linarith
    have : (1 + tilt) * ((tilt - obstacle) / 2) = ((1 + tilt) * (tilt - obstacle)) / 2 := by ring
    rw [this]
    nlinarith
  have hmargR : (1 + tilt) * (padding / 2 * R) ≤ tilt * R - obstacle * ‖q‖ := by
    have h1 : (1 + tilt) * (padding / 2 * R) ≤ (1 + tilt) * ((tilt - obstacle) / 2) * R := by
      have : padding / 2 * R ≤ (tilt - obstacle) / 2 * R :=
        mul_le_mul_of_nonneg_right (by linarith) hR
      nlinarith
    have h2 : (1 + tilt) * ((tilt - obstacle) / 2) * R ≤ (tilt - 2 * obstacle) * R :=
      mul_le_mul_of_nonneg_right h_coeff hR
    have h3 : (tilt - 2 * obstacle) * R ≤ tilt * R - obstacle * ‖q‖ := by
      nlinarith
    linarith
  set ρ0 := (1 + tilt) * (padding / 2 * R) with hρ0_def
  set ρ1 := (1 + tilt) * (padding / 2 * ‖W‖) with hρ1_def
  have hcomb1 : (1 + tilt) * (padding / 2 * ‖z‖) ≤ (1 - t) * ρ0 + t * ρ1 := by
    have hpad_nonneg : 0 ≤ padding / 2 := by linarith
    have htilt_nonneg : 0 ≤ 1 + tilt := by linarith
    have hstep1 : padding / 2 * ‖z‖ ≤ padding / 2 * ((1 - t) * R + t * ‖W‖) :=
      mul_le_mul_of_nonneg_left hznorm hpad_nonneg
    have hstep2 : (1 + tilt) * (padding / 2 * ‖z‖) ≤ (1 + tilt) * (padding / 2 * ((1 - t) * R + t * ‖W‖)) :=
      mul_le_mul_of_nonneg_left hstep1 htilt_nonneg
    have hstep3 : (1 + tilt) * (padding / 2 * ((1 - t) * R + t * ‖W‖)) = (1 - t) * ρ0 + t * ρ1 := by
      rw [hρ0_def, hρ1_def]; ring
    linarith
  have hcomb2 : (1 - t) * ρ0 + t * ρ1 ≤ (if upper then z.im else -z.im) + tilt * |z.re| - obstacle * ‖q‖ := by
    have hL : (1 - t) * ρ0 + t * ρ1 ≤ (1 - t) * (tilt * R - obstacle * ‖q‖) +
        t * ((if upper then W.im else -W.im) + tilt * W.re - obstacle * ‖q‖) := by
      have h1 := mul_le_mul_of_nonneg_left hmargR (sub_nonneg.mpr ht_icc.2)
      have h2 := mul_le_mul_of_nonneg_left hmargW ht_icc.1
      linarith
    have hR_eq : (1 - t) * (tilt * R - obstacle * ‖q‖) +
        t * ((if upper then W.im else -W.im) + tilt * W.re - obstacle * ‖q‖) =
        t * (if upper then W.im else -W.im) + tilt * ((1 - t) * R + t * W.re) - obstacle * ‖q‖ := by
      ring
    rw [hR_eq] at hL
    rw [hσz]
    have : tilt * ((1 - t) * R + t * W.re) ≤ tilt * |z.re| :=
      mul_le_mul_of_nonneg_left hzre_le ht0.le
    linarith
  exact le_trans hcomb1 hcomb2

private lemma z_side {t R : ℝ} {Q W : ℂ} (upper : Bool) (tilt : ℝ)
    (ht_icc : t ∈ Icc (0 : ℝ) 1) (ht0 : 0 < tilt) (ht : tilt < 1 / 8)
    (hQre : 0 < Q.re) (hsecQ : -(tilt / 64 * Q.re) < (if upper then Q.im else -Q.im))
    (hXQ : Q.re ^ 2 + (if upper then Q.im else -Q.im) ^ 2 = ‖Q‖ ^ 2)
    (hQ0 : 0 < ‖Q‖)
    (hR : 0 < R)
    (hDbound : ‖W - Q‖ ≤ tilt * ‖Q‖ / 30) :
    let z := (R : ℂ) + (t : ℂ) * (W - R)
    0 < z.re ∨ 0 < (if upper then z.im else -z.im) := by
  intro z
  have hzre : z.re = (1 - t) * R + t * W.re := by
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.sub_im, sub_zero, Complex.sub_re]
    ring
  have hzim : z.im = t * W.im := by
    simp only [z, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
      Complex.ofReal_re, Complex.sub_re, Complex.sub_im]
    ring
  have hσz : (if upper then z.im else -z.im) = t * (if upper then W.im else -W.im) := by
    cases upper <;> simp [hzim]
  have hreW : |W.re - Q.re| ≤ ‖W - Q‖ := by
    have := Complex.abs_re_le_norm (W - Q)
    rwa [Complex.sub_re] at this
  have hσW := abs_le.mp (sigma_sub_le upper W Q)
  by_cases hσWpos : 0 < (if upper then W.im else -W.im)
  · rcases eq_or_lt_of_le ht_icc.1 with rfl | htpos
    · left; rw [hzre]; simp [hR]
    · right; rw [hσz]; exact mul_pos htpos hσWpos
  · push_neg at hσWpos
    have hWre_pos : 0 < W.re := by
      by_contra hWre_nonpos
      push_neg at hWre_nonpos
      have ha_le : Q.re ≤ tilt * ‖Q‖ / 30 := by
        have := (abs_le.mp hreW).1
        linarith
      have hs_big : ‖Q‖ / 2 ≤ (if upper then Q.im else -Q.im) :=
        sigma_big hQre ha_le ht0 ht hQ0 hsecQ hXQ
      have : tilt * ‖Q‖ / 30 < ‖Q‖ / 2 := by
        have : tilt / 30 < (1 / 2 : ℝ) := by linarith
        nlinarith
      linarith [hσW.1]
    left
    rw [hzre]
    rcases eq_or_lt_of_le ht_icc.1 with rfl | htpos
    · simp [hR]
    · have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht_icc.2
      have h1 : 0 ≤ (1 - t) * R := mul_nonneg h1t hR.le
      have h2 : 0 < t * W.re := mul_pos htpos hWre_pos
      linarith

private lemma z_norm_lower {t R : ℝ} {Q W : ℂ} (upper : Bool) (tilt : ℝ)
    (ht_icc : t ∈ Icc (0 : ℝ) 1) (ht0 : 0 < tilt) (ht : tilt < 1 / 8)
    (hQre : 0 < Q.re) (hsecQ : -(tilt / 64 * Q.re) < (if upper then Q.im else -Q.im))
    (hXQ : Q.re ^ 2 + (if upper then Q.im else -Q.im) ^ 2 = ‖Q‖ ^ 2)
    (hQ0 : 0 < ‖Q‖)
    (hQR : ‖Q‖ ≤ 8 * R)
    (hDbound : ‖W - Q‖ ≤ tilt * ‖Q‖ / 30) :
    let z := (R : ℂ) + (t : ℂ) * (W - R)
    ‖Q‖ / 32 ≤ ‖z‖ := by
  intro z
  have hzre : z.re = (1 - t) * R + t * W.re := by
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.sub_im, sub_zero, Complex.sub_re]
    ring
  have hzim : z.im = t * W.im := by
    simp only [z, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
      Complex.ofReal_re, Complex.sub_re, Complex.sub_im]
    ring
  have hσz : (if upper then z.im else -z.im) = t * (if upper then W.im else -W.im) := by
    cases upper <;> simp [hzim]
  have hreW : |W.re - Q.re| ≤ ‖W - Q‖ := by
    have := Complex.abs_re_le_norm (W - Q)
    rwa [Complex.sub_re] at this
  have hσW := abs_le.mp (sigma_sub_le upper W Q)
  have hz_norm_re : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have hz_norm_im : (if upper then z.im else -z.im) ≤ ‖z‖ := by
    cases upper
    · calc -z.im ≤ |-z.im| := le_abs_self _
        _ = |z.im| := abs_neg _
        _ ≤ ‖z‖ := Complex.abs_im_le_norm z
    · calc z.im ≤ |z.im| := le_abs_self _
        _ ≤ ‖z‖ := Complex.abs_im_le_norm z
  have _hR_pos : 0 < R := by linarith
  have hD240 : ‖W - Q‖ ≤ ‖Q‖ / 240 := by
    have : tilt * ‖Q‖ / 30 ≤ (1 / 8) * ‖Q‖ / 30 := by nlinarith
    linarith
  have hWre_low : - (‖Q‖ / 240) ≤ W.re := by
    have := (abs_le.mp hreW).1
    linarith
  by_cases ht_half : t ≤ 1 / 2
  · have h1t : 1 / 2 ≤ 1 - t := by linarith
    have _h1 : ‖Q‖ / 16 ≤ (1 - t) * R := by
      calc ‖Q‖ / 16 = (1 / 2) * (‖Q‖ / 8) := by ring
        _ ≤ (1 - t) * R := by nlinarith
    have _h2 : - (‖Q‖ / 480) ≤ t * W.re := by
      have ht_sub : 0 ≤ 1 / 2 - t := by linarith
      have hW_sub : 0 ≤ W.re - (- (‖Q‖ / 240)) := by linarith
      have _hprod1 : 0 ≤ (1 / 2 - t) * (‖Q‖ / 240) := mul_nonneg ht_sub (by linarith)
      have _hprod2 : 0 ≤ t * (W.re - (- (‖Q‖ / 240))) := mul_nonneg ht_icc.1 hW_sub
      linarith
    have : ‖Q‖ / 32 ≤ z.re := by
      rw [hzre]
      linarith
    exact le_trans this hz_norm_re
  · have ht_half' : 1 / 2 < t := not_le.mp ht_half
    by_cases hσW16 : ‖Q‖ / 16 ≤ (if upper then W.im else -W.im)
    · have : ‖Q‖ / 32 ≤ (if upper then z.im else -z.im) := by
        rw [hσz]
        have _h1 : (1 / 2) * (‖Q‖ / 16) ≤ t * (if upper then W.im else -W.im) := by
          nlinarith
        linarith
      exact le_trans this hz_norm_im
    · have hσW16' : (if upper then W.im else -W.im) < ‖Q‖ / 16 := not_le.mp hσW16
      have hσQ_up : (if upper then Q.im else -Q.im) ≤ ‖Q‖ / 15 := by
        linarith [hσW.2]
      have hσQ_low : - (‖Q‖ / 15) ≤ (if upper then Q.im else -Q.im) := by
        have : -(tilt / 64 * Q.re) < (if upper then Q.im else -Q.im) := hsecQ
        have : tilt / 64 * Q.re ≤ ‖Q‖ / 15 := by
          have : Q.re ≤ ‖Q‖ := Complex.re_le_norm Q
          nlinarith
        linarith
      have _hQre_big : (14 / 15) * ‖Q‖ ≤ Q.re := by
        by_contra hlt
        have hlt' : Q.re < (14 / 15) * ‖Q‖ := not_le.mp hlt
        have _hsq : (if upper then Q.im else -Q.im) ^ 2 ≤ (‖Q‖ / 15) ^ 2 := by
          nlinarith [hσQ_low, hσQ_up]
        nlinarith
      have hWre_big : ‖Q‖ / 8 ≤ W.re := by
        have := (abs_le.mp hreW).1
        linarith
      have : ‖Q‖ / 32 ≤ z.re := by
        rw [hzre]
        have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht_icc.2
        have _h1 : (1 - t) * (‖Q‖ / 8) ≤ (1 - t) * R := mul_le_mul_of_nonneg_left (by linarith) h1t
        have _h2 : t * (‖Q‖ / 8) ≤ t * W.re := mul_le_mul_of_nonneg_left hWre_big ht_icc.1
        have _h3 : ‖Q‖ / 8 = (1 - t) * (‖Q‖ / 8) + t * (‖Q‖ / 8) := by ring
        linarith
      exact le_trans this hz_norm_re

private lemma last_slot_norm (G : AdditiveLateralGeometry) (S : AdditiveASpec) (upper : Bool)
    {q z Q : ℂ} (y : AdditiveABoundedPoint S)
    (hq0 : q ≠ 0) (hz0 : z ≠ 0)
    (hlogq : G.logarithm upper ‖q‖ (2 * ‖Q‖) q = Complex.log q)
    (hlogz : G.logarithm upper ‖q‖ (2 * ‖Q‖) z = Complex.log z) :
    ‖lateralSlowProfiles G S.slow upper ‖q‖ (2 * ‖Q‖) (passagePoint S (q, Q, y) z) (Fin.last S.slow.count)‖ =
      ‖y.1‖ * (‖q‖ / ‖z‖) := by
  have hl : Fin.last S.slow.count = Fin.natAdd S.slow.count 0 := rfl
  have hval : (passagePoint S (q, Q, y) z).2.2 (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = y.1 := by
    simp [passagePoint, passageParameters, Fin.append_left, Fin.append_right, hl]
  have hw : additiveSlowWeight S.slow (Fin.last S.slow.count) = -1 := by
    rw [additiveSlowWeight]
    exact Fin.append_right _ _ 0
  have hprof : lateralSlowProfiles G S.slow upper ‖q‖ (2 * ‖Q‖) (passagePoint S (q, Q, y) z) (Fin.last S.slow.count) =
      y.1 * Complex.exp (- (Complex.log z - Complex.log q)) := by
    unfold lateralSlowProfiles
    rw [hval, hw]
    have hnotpos : ¬ (0 < (-1 : ℚ)) := by norm_num
    dsimp only [passagePoint]
    rw [if_neg hnotpos, hlogz, hlogq]
    congr 1
    ring
  rw [hprof, norm_mul]
  congr 1
  have heq : - (Complex.log z - Complex.log q) = (((-1 : ℚ) : ℂ) * (Complex.log z - Complex.log q)) := by
    simp
  rw [heq, norm_exp_mul_sub (-1) hz0 hq0]
  have : ((-1 : ℚ) : ℝ) = -1 := by norm_num
  rw [this, Real.rpow_neg (by positivity), Real.rpow_one, inv_div]

private lemma castAdd_slot_norm_pos (G : AdditiveLateralGeometry) (S : AdditiveASpec) (upper : Bool)
    {q z Q : ℂ} (y : AdditiveABoundedPoint S) (j : Fin S.slow.count) (hj : 0 < S.slow.exponent j)
    (hz0 : z ≠ 0) (hQ0 : Q ≠ 0)
    (hlogz : G.logarithm upper ‖q‖ (2 * ‖Q‖) z = Complex.log z) :
    ‖lateralSlowProfiles G S.slow upper ‖q‖ (2 * ‖Q‖) (passagePoint S (q, Q, y) z) (Fin.castAdd 1 j)‖ =
      ‖y.2.1 j‖ * (‖z‖ / ‖Q‖) ^ ((S.slow.exponent j : ℚ) : ℝ) := by
  have hw : additiveSlowWeight S.slow (Fin.castAdd 1 j) = S.slow.exponent j := by
    rw [additiveSlowWeight]
    exact Fin.append_left _ _ j
  have hval : (passagePoint S (q, Q, y) z).2.2 (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 j)) =
      y.2.1 j * Complex.exp (- ((S.slow.exponent j : ℚ) : ℂ) * Complex.log Q) := by
    have hnotneg : ¬ (S.slow.exponent j < 0) := not_lt.mpr hj.le
    simp [passagePoint, passageParameters, Fin.append_left, hnotneg]
  have hprof : lateralSlowProfiles G S.slow upper ‖q‖ (2 * ‖Q‖) (passagePoint S (q, Q, y) z) (Fin.castAdd 1 j) =
      y.2.1 j * Complex.exp (((S.slow.exponent j : ℚ) : ℂ) * (Complex.log z - Complex.log Q)) := by
    unfold lateralSlowProfiles
    rw [hval, hw]
    dsimp only [passagePoint]
    rw [if_pos hj, hlogz, mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [hprof, norm_mul, norm_exp_mul_sub (S.slow.exponent j) hz0 hQ0]

private lemma castAdd_slot_norm_neg (G : AdditiveLateralGeometry) (S : AdditiveASpec) (upper : Bool)
    {q z Q : ℂ} (y : AdditiveABoundedPoint S) (j : Fin S.slow.count) (hj : S.slow.exponent j < 0)
    (hq0 : q ≠ 0) (hz0 : z ≠ 0)
    (hlogq : G.logarithm upper ‖q‖ (2 * ‖Q‖) q = Complex.log q)
    (hlogz : G.logarithm upper ‖q‖ (2 * ‖Q‖) z = Complex.log z) :
    ‖lateralSlowProfiles G S.slow upper ‖q‖ (2 * ‖Q‖) (passagePoint S (q, Q, y) z) (Fin.castAdd 1 j)‖ =
      ‖y.2.1 j‖ * (‖q‖ / ‖z‖) ^ |((S.slow.exponent j : ℚ) : ℝ)| := by
  have hw : additiveSlowWeight S.slow (Fin.castAdd 1 j) = S.slow.exponent j := by
    rw [additiveSlowWeight]
    exact Fin.append_left _ _ j
  have hnotpos : ¬ (0 < S.slow.exponent j) := not_lt.mpr hj.le
  have hval : (passagePoint S (q, Q, y) z).2.2 (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 j)) = y.2.1 j := by
    simp [passagePoint, passageParameters, Fin.append_left, hj]
  have hprof : lateralSlowProfiles G S.slow upper ‖q‖ (2 * ‖Q‖) (passagePoint S (q, Q, y) z) (Fin.castAdd 1 j) =
      y.2.1 j * Complex.exp (((-S.slow.exponent j : ℚ) : ℂ) * (Complex.log q - Complex.log z)) := by
    unfold lateralSlowProfiles
    rw [hval, hw]
    dsimp only [passagePoint]
    rw [if_neg hnotpos, hlogz, hlogq]
    congr 1
    push_cast
    ring
  rw [hprof, norm_mul, norm_exp_mul_sub (-S.slow.exponent j) hq0 hz0]
  have habs : ((-S.slow.exponent j : ℚ) : ℝ) = |((S.slow.exponent j : ℚ) : ℝ)| := by
    have : ((S.slow.exponent j : ℚ) : ℝ) < 0 := by exact_mod_cast hj
    rw [abs_of_neg this]
    push_cast; ring
  rw [habs]



set_option maxHeartbeats 800000

/-- The segment from the anchor `R` to the outer endpoint `W` lies in the right half of the lateral polygon at the
moduli `‖q‖, 2 ‖Q‖`, at distance at least `‖Q‖ / 16` from `0`, its points are working points with lateral formal arguments
in the room of the common primitives, and the lateral logarithm at `q` is the principal one.
The outer endpoint can have `re W < 0` (`Q` with large imaginary part and an
imaginary correction). The segment still stays on the principal side of the polygon: for `upper`, `im` is `t · im W`; if `im W ≤ 0`
then `-(α₀ re Q) < im Q ≤ …` forces `re W > 0` (`W = Q (1 + O(‖δ‖))`, `‖W - Q‖ ≤ 16 ‖δ‖ ‖Q‖`), so every point has `re > 0` or `im > 0`;
the angle between `R` and `W` is at most `π/2 + 32 ‖δ‖`, so the segment stays at distance `≥ min (R, ‖W‖)/3 ≥ ‖Q‖/32` from `0`; it lies
in the polygon because on `im ≥ 0` (resp. `re > 0`) the polygon is convex near the segment: the obstacle condition holds at both
ends and is affine along the segment on each side of `re = 0`. In detail (with `0 < re` replaced as above):
`W = inverseAction (q, δ, Q)` with `‖W - Q‖ ≤ 16 ‖δ‖ ‖Q‖` (`inverseAction_spec`, `clockRoom_mem_inverseActionRoom`),
`Re Q > Re q > θ₀` and `-(α₀ Re Q) < ±Im Q` (wide room), so `Re W > 0` and `W` is in the polygon (`passagePath_geometry` at the
output parameter). `R` is real with `‖Q‖/8 ≤ R ≤ 8 ‖Q‖ < factor · 2 ‖Q‖` and `‖q‖ < 2 R`, so `obstacle ‖q‖ - tilt R < 0`
(`obstacle < tilt/4`): `R` is in the polygon. On `Re z > 0` the polygon is an intersection of half-planes (`|re| = re`), hence
convex: the segment stays in it. `‖γ t‖ ≥ Re γ t ≥ min (R, Re W) ≥ ‖Q‖/16`. Working point: the parameter domain (`q` in the
inner room, amplitudes in the box at `2 ‖Q‖`), and the ball of radius `padding/2 · ‖γ t‖` in the polygon (`padding` is at most
`tilt`, `radial_room` at `w = 2 ‖Q‖`; the distance from `γ t` to the obstacle line is at least `tilt Re γ t / 4`, to the outer
edges at least `‖Q‖`). Lateral formal arguments: `|exp (r log_L z)| = |z|^r` (`L.geometry.exponential`), positive profiles
`‖χ‖ |γ/Q|^e ≤ ‖χ‖ 9^E`, negative `‖χ‖ |q/γ|^{|e|} ≤ ‖χ‖ 16^E`, correction `16 ‖δ‖`, all below `P.profileRadius` by the core fraction.
`log_L q = Complex.log q`: `lateral_logarithm_eq_log` (`Re q > 0`). Source: `06-additive.tex:193–228,851–866`. -/
theorem slopeSegment_geometry {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {θ₀ s₀ α₀ κ : ℝ}
    (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) (hs₀ : 1 ≤ s₀) (hα₀ : 0 < α₀)
    (hα₀t : α₀ ≤ L.geometry.tilt / 64) (hκ : 0 < κ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) (upper : Bool) :
    ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → ∀ w ∈ additiveAChargeRoom C κ
          (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
          (7 / 4 * (c' * P.parameterRadius)),
    ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
      L.geometry.logarithm upper ‖q‖ (2 * ‖Q‖) q = Complex.log q ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        let z := (R : ℂ) + (t : ℂ) * (inverseAction (q, (additiveAComplexBoundedCLM C w).1, Q) - R)
        z ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt ‖q‖
          (2 * ‖Q‖) upper ∧ (0 < z.re ∨ 0 < (if upper then z.im else -z.im)) ∧ ‖Q‖ / 32 ≤ ‖z‖ ∧
        additiveAWorkingPoint L A.formal.profileRadius A.formal.parameterRadius upper ‖q‖ (2 * ‖Q‖)
          (passagePoint S (q, Q, (additiveAComplexBoundedCLM C w)) z) ∧
        lateralFormalArguments L.geometry S upper ‖q‖ (2 * ‖Q‖) (passagePoint S (q, Q, (additiveAComplexBoundedCLM C w)) z) ∈
          formalSlowRoom S (P.profileRadius / 2) (P.parameterRadius / 2) := by
  intro q Q hqQ w hw R hQR hRQ hqR
  set y := additiveAComplexBoundedCLM C w with hy_def
  set W := inverseAction (q, y.1, Q) with hW_def
  have hw' : w ∈ additiveAChargeRoom C κ
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius)) := hw
  obtain ⟨hδr, hχr, -, hηr⟩ : ‖y.1‖ < 7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius)
      L.geometry.tilt) ∧ ‖y.2.1‖ < 7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius)
      L.geometry.tilt) ∧ ‖y.2.2.1‖ < 7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius)
      L.geometry.tilt) ∧ ‖y.2.2.2 - complexify S.parameterCenter‖ < 7 / 4 * (c' * P.parameterRadius) :=
    hw'.1
  obtain ⟨_hqθ, hK3, hsl, _hsecq, _hsecQ⟩ : θ₀ < q.re ∧ 3 * ‖q‖ < ‖Q‖ ∧
      s₀ * Real.log ‖Q‖ < (Q - q).re ∧ -(α₀ * q.re) < (if upper then q.im else -q.im) ∧
      -(α₀ * Q.re) < (if upper then Q.im else -Q.im) := id hqQ
  have hθ1 : (1 : ℝ) ≤ θ₀ := by linarith [le_max_left 1 L.geometry.threshold]
  have hqre : 0 < q.re := by linarith
  have hq0 : q ≠ 0 := by rintro rfl; simp at hqre
  have hK0 : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have h1Q : 1 ≤ ‖Q‖ := by linarith [Complex.re_le_norm q]
  have hlog1 : 0 ≤ Real.log ‖Q‖ := Real.log_nonneg h1Q
  have hQre : 0 < Q.re := by
    rw [Complex.sub_re] at hsl
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s₀) hlog1]
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQre
  have hN0 : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  have hthrq : L.geometry.threshold < ‖q‖ := by
    have : L.geometry.threshold + 2 ≤ θ₀ :=
      le_trans (by linarith [le_max_right 1 L.geometry.threshold]) hθ₀
    linarith [Complex.re_le_norm q]
  have ht0 : 0 < L.geometry.tilt := L.geometry.tilt_positive
  have ht : L.geometry.tilt < 1 / 8 := L.geometry.tilt_small
  have hα8 : α₀ ≤ 1 / 8 := by linarith
  have hc2 : c' ≤ 1 / 2000 := le_trans hcc (core_fraction_le _)
  have hPpos : 0 < P.profileRadius := P.profileRadius_positive
  have hPA : 8 * P.profileRadius < A.formal.profileRadius := P.profile_inside
  have hPparpos : 0 < P.parameterRadius := P.parameterRadius_positive
  have hApos : 0 < A.formal.profileRadius := A.formal.profileRadius_positive
  have hsec_q : -((L.geometry.tilt / 64) * q.re) < (if upper then q.im else -q.im) := by
    have := mul_le_mul_of_nonneg_right hα₀t hqre.le
    linarith
  have hpolyq := inner_polygon L.geometry.factor L.geometry.slope L.geometry.obstacle
    L.geometry.tilt upper L.geometry.factor_large L.geometry.slope_large ht0 ht
    L.geometry.obstacle_positive L.geometry.obstacle_small hqre rfl hK3 hN0 hsec_q
  have h4q : 4 * ‖q‖ < 2 * ‖Q‖ := by linarith [hK3, hK0]
  have hinner : q ∈ L.geometry.innerRoom upper ‖q‖ (2 * ‖Q‖) :=
    ⟨hpolyq, half_lt_self hK0, by linarith [hK0]⟩
  have hlogq : L.geometry.logarithm upper ‖q‖ (2 * ‖Q‖) q = Complex.log q :=
    lateral_logarithm_eq_log L.geometry upper hthrq h4q hpolyq (Or.inl hqre)
  have hδ_small : ‖y.1‖ ≤ 7 * L.geometry.tilt / 8000 := by
    have hmin : min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt ≤ L.geometry.tilt :=
      min_le_right _ _
    have h1 := mul_le_mul_of_nonneg_left hmin hc'.le
    have h2 := mul_le_mul_of_nonneg_right hc2 ht0.le
    linarith
  have hδ64 : ‖y.1‖ < 1 / 64 := by linarith
  have hmem : (q, y.1, Q) ∈ inverseActionRoom :=
    clockRoom_mem_inverseActionRoom hθ1 (by linarith) hα₀ hα8 hqQ hδ64
  have hnear16 := (inverseAction_spec.2 (q, y.1, Q) hmem).2.1
  have hDbound : ‖W - Q‖ ≤ L.geometry.tilt * ‖Q‖ / 30 := by
    calc ‖W - Q‖ ≤ 16 * ‖y.1‖ * ‖Q‖ := hnear16
      _ ≤ 16 * (7 * L.geometry.tilt / 8000) * ‖Q‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg Q)
        exact mul_le_mul_of_nonneg_left hδ_small (by norm_num)
      _ ≤ L.geometry.tilt * ‖Q‖ / 30 := by
        have : 16 * (7 * L.geometry.tilt / 8000) = 7 / 500 * L.geometry.tilt := by ring
        rw [this]
        have : 7 / 500 * L.geometry.tilt ≤ L.geometry.tilt / 30 := by
          have : (7 : ℝ) / 500 ≤ 1 / 30 := by norm_num
          nlinarith
        nlinarith [norm_nonneg Q]
  have hsQ : -((L.geometry.tilt / 64) * Q.re) < (if upper then Q.im else -Q.im) := by
    have := mul_le_mul_of_nonneg_right hα₀t hQre.le
    linarith
  have hXQ : Q.re ^ 2 + (if upper then Q.im else -Q.im) ^ 2 = ‖Q‖ ^ 2 := by
    have hsq : ‖Q‖ ^ 2 = Q.re ^ 2 + Q.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hsq]
    cases upper <;> simp
  have hoK : L.geometry.obstacle * ‖q‖ ≤ L.geometry.tilt / 4 * ‖Q‖ := by
    have h1 := mul_le_mul_of_nonneg_right L.geometry.obstacle_small.le hK0.le
    have h2 := mul_le_mul_of_nonneg_left (by linarith : ‖q‖ ≤ ‖Q‖)
      (by linarith [L.geometry.tilt_positive] : (0 : ℝ) ≤ L.geometry.tilt / 4)
    linarith
  have hmargQ := margin_real hQre hsQ hXQ hN0 ht0 ht hoK
  have hreW := abs_le.mp (by
    have := Complex.abs_re_le_norm (W - Q)
    rwa [Complex.sub_re] at this)
  have hbudget := margin_budget ht0 ht hN0 (norm_nonneg _) hDbound
  have hW_norm : ‖W‖ ≤ 8 * ‖Q‖ := by
    have h1 : ‖W‖ ≤ ‖Q‖ + ‖W - Q‖ := by
      calc ‖W‖ = ‖Q + (W - Q)‖ := by ring_nf
        _ ≤ ‖Q‖ + ‖W - Q‖ := norm_add_le _ _
    have h2 : ‖W - Q‖ ≤ ‖Q‖ := by
      have hlt : L.geometry.tilt * ‖Q‖ / 30 ≤ (1 / 8 : ℝ) * ‖Q‖ / 30 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)
      linarith [hDbound, hlt, norm_nonneg Q]
    linarith [h1, h2, norm_nonneg Q]
  have hp := padding_le_tilt L.geometry upper hthrq (by linarith [hK3, hK0] : 4 * ‖q‖ < 2 * ‖Q‖)
  have hp16 : L.geometry.padding / 2 ≤ 1 / 16 := by linarith [hp, L.geometry.obstacle_positive, ht]
  have hρ_le : L.geometry.padding / 2 * ‖W‖ ≤ L.geometry.tilt / 2 * (‖Q‖ + ‖W - Q‖) := by
    have h1 : L.geometry.padding / 2 * ‖W‖ ≤ L.geometry.tilt / 2 * ‖W‖ :=
      mul_le_mul_of_nonneg_right (by linarith [L.geometry.obstacle_positive]) (norm_nonneg _)
    have h2 : ‖W‖ ≤ ‖Q‖ + ‖W - Q‖ := by
      calc ‖W‖ = ‖Q + (W - Q)‖ := by ring_nf
        _ ≤ ‖Q‖ + ‖W - Q‖ := norm_add_le _ _
    calc L.geometry.padding / 2 * ‖W‖ ≤ L.geometry.tilt / 2 * ‖W‖ := h1
      _ ≤ L.geometry.tilt / 2 * (‖Q‖ + ‖W - Q‖) :=
        mul_le_mul_of_nonneg_left h2 (by linarith [ht0])
  have hmargW : (1 + L.geometry.tilt) * (L.geometry.padding / 2 * ‖W‖) ≤
      (if upper then W.im else -W.im) + L.geometry.tilt * W.re - L.geometry.obstacle * ‖q‖ := by
    have h1 : (1 + L.geometry.tilt) * (L.geometry.padding / 2 * ‖W‖) ≤
        (1 + L.geometry.tilt) * (L.geometry.tilt / 2 * (‖Q‖ + ‖W - Q‖)) :=
      mul_le_mul_of_nonneg_left hρ_le (by linarith)
    have h2 : (1 + L.geometry.tilt) * (L.geometry.tilt / 2 * (‖Q‖ + ‖W - Q‖)) ≤
        5 / 8 * L.geometry.tilt * ‖Q‖ - (1 + L.geometry.tilt) * ‖W - Q‖ := hbudget
    have h3 : 5 / 8 * L.geometry.tilt * ‖Q‖ ≤
        (if upper then Q.im else -Q.im) + L.geometry.tilt * Q.re - L.geometry.obstacle * ‖q‖ := hmargQ
    have h4 : L.geometry.tilt * (Q.re - ‖W - Q‖) ≤ L.geometry.tilt * W.re :=
      mul_le_mul_of_nonneg_left (by linarith [hreW.1]) ht0.le
    have h5 : (if upper then Q.im else -Q.im) - ‖W - Q‖ ≤ (if upper then W.im else -W.im) := by
      have := (abs_le.mp (sigma_sub_le upper W Q)).1
      linarith [this]
    linarith [h1, h2, h3, h4, h5]
  have hcpow : c' * (8 * additiveAChargeRadius (additiveARoomDenominator (additiveARoomData S))) ^
      (additiveARoomDenominator (additiveARoomData S) *
        (1 + additiveARoomExponentBound (additiveARoomData S))) ≤ 1 / 2000 := by
    have hcc' := hcc
    unfold additiveAChargeCoreFraction at hcc'
    have hpow0 : 0 < (8 * additiveAChargeRadius (additiveARoomDenominator (additiveARoomData S))) ^
        (additiveARoomDenominator (additiveARoomData S) *
          (1 + additiveARoomExponentBound (additiveARoomData S))) := by
      apply pow_pos
      unfold additiveAChargeRadius
      have := Nat.cast_nonneg (α := ℝ) (additiveARoomDenominator (additiveARoomData S))
      positivity
    have h := (le_div_iff₀ hpow0).mp hcc'
    unfold additiveAChargeFraction at h
    have hF : passageFraction (additiveARoomData S) ≤ 1 / 2000 := by
      unfold passageFraction
      exact min_le_left _ _
    linarith [h, hF]
  have hcs_pos : ∀ j : Fin S.slow.count, c' * (if 0 < S.slow.exponent j then
      (2 : ℝ) ^ ((S.slow.exponent j : ℚ) : ℝ) else 1) ≤ 1 / 2000 := by
    intro j
    by_cases hpos : 0 < S.slow.exponent j
    · simp only [hpos, ite_true]
      calc c' * (2 : ℝ) ^ ((S.slow.exponent j : ℚ) : ℝ)
          ≤ c' * (8 * additiveAChargeRadius (additiveARoomDenominator (additiveARoomData S))) ^
            (additiveARoomDenominator (additiveARoomData S) *
              (1 + additiveARoomExponentBound (additiveARoomData S))) :=
            mul_le_mul_of_nonneg_left (two_pow_le S j) hc'.le
        _ ≤ 1 / 2000 := hcpow
    · simp only [hpos, ite_false]
      linarith
  have hs_nonneg : ∀ j : Fin S.slow.count, 0 ≤ (if 0 < S.slow.exponent j then
      (2 : ℝ) ^ ((S.slow.exponent j : ℚ) : ℝ) else 1) := by
    intro j
    split_ifs <;> positivity
  have hδA : ‖y.1‖ < A.formal.profileRadius := by
    have := amp_bound hc' hc2 hPpos hPA ht0 hδr (norm_nonneg _) zero_le_one
      (by linarith : c' * 1 ≤ 1 / 2000)
    simpa using this
  have hχA : ∀ j : Fin S.slow.count, ‖y.2.1 j‖ * (if 0 < S.slow.exponent j then
      (2 : ℝ) ^ ((S.slow.exponent j : ℚ) : ℝ) else 1) < A.formal.profileRadius := by
    intro j
    have hm : ‖y.2.1 j‖ < 7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius)
        L.geometry.tilt) := lt_of_le_of_lt (norm_le_pi_norm y.2.1 j) hχr
    exact amp_bound hc' hc2 hPpos hPA ht0 hm (norm_nonneg _) (hs_nonneg j) (hcs_pos j)
  have hPparA : 8 * P.parameterRadius < A.formal.parameterRadius := P.parameter_inside
  have hηA : ‖y.2.2.2 - complexify S.parameterCenter‖ < A.formal.parameterRadius := by
    have h1 : c' * P.parameterRadius ≤ 1 / 2000 * P.parameterRadius :=
      mul_le_mul_of_nonneg_right hc2 hPparpos.le
    linarith [hηr, h1, hPparA, hPparpos]
  have hrad := radial_box_mem S hQ0 y.2.1 y.2.2.2 A.formal.profileRadius
    A.formal.parameterRadius hApos hδA hχA hηA
  have hy2_j : ∀ j : Fin S.slow.count, ‖y.2.1 j‖ < 7 / 4 * (c' * P.profileRadius) := by
    intro j
    have hm : ‖y.2.1 j‖ < 7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt) :=
      lt_of_le_of_lt (norm_le_pi_norm y.2.1 j) hχr
    have hmin : min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt ≤ P.profileRadius :=
      le_trans (min_le_left _ _) (min_le_left _ _)
    have h1 : c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt ≤ c' * P.profileRadius :=
      mul_le_mul_of_nonneg_left hmin hc'.le
    have h2 : 7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt) ≤
        7 / 4 * (c' * P.profileRadius) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    exact lt_of_lt_of_le hm h2
  have hR_pos : 0 < R := by linarith
  have hR_bound : ‖Q‖ ≤ 8 * R := by linarith
  refine ⟨hlogq, fun t ht_icc => ?_⟩
  intro z
  have hz_def : z = (R : ℂ) + (t : ℂ) * (W - R) := rfl
  have hmarg_z := segment_margin t ht_icc ht0 ht L.geometry.obstacle_positive
    L.geometry.obstacle_small.le (by linarith [L.geometry.padding_positive]) hp
    hR_pos.le (by linarith [hqR]) hmargW
  have hz_norm : ‖z‖ ≤ 8 * ‖Q‖ := by
    have h1 : z = ((1 - t : ℝ) : ℂ) * (R : ℂ) + (t : ℂ) * W := by
      rw [hz_def]; push_cast; ring
    rw [h1]
    have h2 := norm_add_le (((1 - t : ℝ) : ℂ) * (R : ℂ)) ((t : ℂ) * W)
    have ht_norm : ‖((t : ℝ) : ℂ)‖ = t := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht_icc.1]
    have h1t_norm : ‖((1 - t : ℝ) : ℂ)‖ = 1 - t := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht_icc.2)]
    have hR_norm : ‖(R : ℂ)‖ = R := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR_pos.le]
    rw [norm_mul, norm_mul, ht_norm, h1t_norm, hR_norm] at h2
    have hR8 : R ≤ 8 * ‖Q‖ := by
      calc R ≤ 4 * 2 * ‖Q‖ := hRQ
        _ = 8 * ‖Q‖ := by ring
    have h1' := mul_le_mul_of_nonneg_left hR8 (sub_nonneg.mpr ht_icc.2)
    have h2' := mul_le_mul_of_nonneg_left hW_norm ht_icc.1
    have h3 : (1 - t) * R + t * ‖W‖ ≤ (1 - t) * (8 * ‖Q‖) + t * (8 * ‖Q‖) := add_le_add h1' h2'
    have h4 : (1 - t) * (8 * ‖Q‖) + t * (8 * ‖Q‖) = 8 * ‖Q‖ := by ring
    exact le_trans h2 (h3.trans (le_of_eq h4))
  have hz_bound : ‖z‖ + L.geometry.padding / 2 * ‖z‖ ≤ 10 * ‖Q‖ := by
    have hpz : L.geometry.padding / 2 * ‖z‖ ≤ (1 / 16 : ℝ) * (8 * ‖Q‖) :=
      mul_le_mul hp16 hz_norm (norm_nonneg _) (by norm_num)
    have hsum : ‖z‖ + L.geometry.padding / 2 * ‖z‖ ≤ 8 * ‖Q‖ + (1 / 16 : ℝ) * (8 * ‖Q‖) :=
      add_le_add hz_norm hpz
    have h17 : 8 * ‖Q‖ + (1 / 16 : ℝ) * (8 * ‖Q‖) ≤ 10 * ‖Q‖ := by
      have : 8 * ‖Q‖ + (1 / 16 : ℝ) * (8 * ‖Q‖) = (17 / 2 : ℝ) * ‖Q‖ := by ring
      rw [this]
      have : (17 / 2 : ℝ) ≤ 10 := by norm_num
      exact mul_le_mul_of_nonneg_right this (norm_nonneg Q)
    exact le_trans hsum h17
  have hzside := z_side upper L.geometry.tilt ht_icc ht0 ht hQre hsQ hXQ hN0 hR_pos hDbound
  have hznorm_lower := z_norm_lower upper L.geometry.tilt ht_icc ht0 ht hQre hsQ hXQ hN0 hR_bound hDbound
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (div_pos hN0 (by norm_num)) hznorm_lower
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  have hρ_pos : 0 < L.geometry.padding / 2 * ‖z‖ :=
    mul_pos (div_pos L.geometry.padding_positive (by norm_num)) hz_pos
  have hball_z := ball_polygon_segment L.geometry.factor L.geometry.slope
    L.geometry.obstacle L.geometry.tilt (L.geometry.padding / 2 * ‖z‖) upper
    L.geometry.factor_large L.geometry.slope_large hN0 ht0 hρ_pos.le hz_bound hmarg_z
  have hzpoly : z ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
      L.geometry.tilt ‖q‖ (2 * ‖Q‖) upper :=
    hball_z (Metric.mem_ball_self hρ_pos)
  have hlogz : L.geometry.logarithm upper ‖q‖ (2 * ‖Q‖) z = Complex.log z :=
    lateral_logarithm_eq_log L.geometry upper hthrq h4q hzpoly hzside
  have hworking : additiveAWorkingPoint L A.formal.profileRadius A.formal.parameterRadius upper ‖q‖ (2 * ‖Q‖)
      (passagePoint S (q, Q, y) z) := by
    have hdom : z ∈ L.geometry.domain upper ‖q‖ (2 * ‖Q‖) := Or.inl (Or.inl hzpoly)
    exact ⟨⟨hinner, hdom, hrad⟩, hzpoly, hball_z⟩
  have hM_pos : 0 < (8 * additiveAChargeRadius (additiveARoomDenominator (additiveARoomData S))) ^
      (additiveARoomDenominator (additiveARoomData S) *
        (1 + additiveARoomExponentBound (additiveARoomData S))) := by
    apply pow_pos
    unfold additiveAChargeRadius
    positivity
  have hP_quarter : 7 / 4 * (1 / 2000 : ℝ) * P.profileRadius < 4 * (P.profileRadius / 2) := by
    have : (7 / 4 : ℝ) * (1 / 2000) < 2 := by norm_num
    calc 7 / 4 * (1 / 2000 : ℝ) * P.profileRadius = (7 / 4 * (1 / 2000 : ℝ)) * P.profileRadius := by ring
      _ < 2 * P.profileRadius := mul_lt_mul_of_pos_right this hPpos
      _ = 4 * (P.profileRadius / 2) := by ring
  have hpos_slot : ∀ j (hj_pos : 0 < S.slow.exponent j),
      ‖y.2.1 j‖ * (‖z‖ / ‖Q‖) ^ ((S.slow.exponent j : ℚ) : ℝ) < 4 * (P.profileRadius / 2) := by
    intro j hj_pos
    have hzQ0 : 0 ≤ ‖z‖ / ‖Q‖ := div_nonneg (norm_nonneg _) (norm_nonneg _)
    have hzQ16 : ‖z‖ / ‖Q‖ ≤ 16 := by
      have : ‖z‖ / ‖Q‖ ≤ 8 := by rw [div_le_iff₀ hN0]; exact hz_norm
      exact this.trans (by norm_num)
    have hrpow := rpow_le_charge_power S j hzQ0 hzQ16
    have he : ((S.slow.exponent j : ℚ) : ℝ) = |((S.slow.exponent j : ℚ) : ℝ)| :=
      (abs_of_pos (by exact_mod_cast hj_pos)).symm
    have h1 : ‖y.2.1 j‖ * (‖z‖ / ‖Q‖) ^ ((S.slow.exponent j : ℚ) : ℝ) =
        ‖y.2.1 j‖ * (‖z‖ / ‖Q‖) ^ |((S.slow.exponent j : ℚ) : ℝ)| :=
      congrArg (fun u => ‖y.2.1 j‖ * (‖z‖ / ‖Q‖) ^ u) he
    have h2 : ‖y.2.1 j‖ * (‖z‖ / ‖Q‖) ^ |((S.slow.exponent j : ℚ) : ℝ)| ≤
        ‖y.2.1 j‖ * (8 * additiveAChargeRadius (additiveARoomDenominator (additiveARoomData S))) ^
          (additiveARoomDenominator (additiveARoomData S) *
            (1 + additiveARoomExponentBound (additiveARoomData S))) :=
      mul_le_mul_of_nonneg_left hrpow (norm_nonneg _)
    have h3 : ‖y.2.1 j‖ * (8 * additiveAChargeRadius (additiveARoomDenominator (additiveARoomData S))) ^
        (additiveARoomDenominator (additiveARoomData S) *
          (1 + additiveARoomExponentBound (additiveARoomData S))) <
        7 / 4 * (c' * P.profileRadius) *
          (8 * additiveAChargeRadius (additiveARoomDenominator (additiveARoomData S))) ^
            (additiveARoomDenominator (additiveARoomData S) *
              (1 + additiveARoomExponentBound (additiveARoomData S))) :=
      mul_lt_mul_of_pos_right (hy2_j j) hM_pos
    have h4 : 7 / 4 * (c' * P.profileRadius) *
        (8 * additiveAChargeRadius (additiveARoomDenominator (additiveARoomData S))) ^
          (additiveARoomDenominator (additiveARoomData S) *
            (1 + additiveARoomExponentBound (additiveARoomData S))) =
        7 / 4 * (c' * (8 * additiveAChargeRadius (additiveARoomDenominator (additiveARoomData S))) ^
          (additiveARoomDenominator (additiveARoomData S) *
            (1 + additiveARoomExponentBound (additiveARoomData S)))) * P.profileRadius := by ring
    have h5 : 7 / 4 * (c' * (8 * additiveAChargeRadius (additiveARoomDenominator (additiveARoomData S))) ^
        (additiveARoomDenominator (additiveARoomData S) *
          (1 + additiveARoomExponentBound (additiveARoomData S)))) * P.profileRadius ≤
        7 / 4 * (1 / 2000) * P.profileRadius :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcpow (by norm_num)) hPpos.le
    have h3' : ‖y.2.1 j‖ * (8 * additiveAChargeRadius (additiveARoomDenominator (additiveARoomData S))) ^
        (additiveARoomDenominator (additiveARoomData S) *
          (1 + additiveARoomExponentBound (additiveARoomData S))) <
        7 / 4 * (1 / 2000) * P.profileRadius := by
      rw [h4] at h3
      exact lt_of_lt_of_le h3 h5
    rw [h1]
    exact (lt_of_le_of_lt h2 h3').trans hP_quarter
  have hneg_slot : ∀ j (hj_neg : S.slow.exponent j < 0),
      ‖y.2.1 j‖ * (‖q‖ / ‖z‖) ^ |((S.slow.exponent j : ℚ) : ℝ)| < 4 * (P.profileRadius / 2) := by
    intro j _hj_neg
    have hqz0 : 0 ≤ ‖q‖ / ‖z‖ := div_nonneg (norm_nonneg _) (norm_nonneg _)
    have hqz16 : ‖q‖ / ‖z‖ ≤ 16 := by
      rw [div_le_iff₀ hz_pos]
      have h1 : ‖q‖ ≤ ‖Q‖ / 3 := by linarith [hK3]
      have h2 : (‖Q‖ : ℝ) / 3 ≤ 16 * (‖Q‖ / 32) := by linarith [hN0]
      have h3 : 16 * (‖Q‖ / 32) ≤ 16 * ‖z‖ := mul_le_mul_of_nonneg_left hznorm_lower (by norm_num)
      exact h1.trans (h2.trans h3)
    have hrpow := rpow_le_charge_power S j hqz0 hqz16
    have h2 : ‖y.2.1 j‖ * (‖q‖ / ‖z‖) ^ |((S.slow.exponent j : ℚ) : ℝ)| ≤
        ‖y.2.1 j‖ * (8 * additiveAChargeRadius (additiveARoomDenominator (additiveARoomData S))) ^
          (additiveARoomDenominator (additiveARoomData S) *
            (1 + additiveARoomExponentBound (additiveARoomData S))) :=
      mul_le_mul_of_nonneg_left hrpow (norm_nonneg _)
    have h3 : ‖y.2.1 j‖ * (8 * additiveAChargeRadius (additiveARoomDenominator (additiveARoomData S))) ^
        (additiveARoomDenominator (additiveARoomData S) *
          (1 + additiveARoomExponentBound (additiveARoomData S))) <
        7 / 4 * (c' * P.profileRadius) *
          (8 * additiveAChargeRadius (additiveARoomDenominator (additiveARoomData S))) ^
            (additiveARoomDenominator (additiveARoomData S) *
              (1 + additiveARoomExponentBound (additiveARoomData S))) :=
      mul_lt_mul_of_pos_right (hy2_j j) hM_pos
    have h4 : 7 / 4 * (c' * P.profileRadius) *
        (8 * additiveAChargeRadius (additiveARoomDenominator (additiveARoomData S))) ^
          (additiveARoomDenominator (additiveARoomData S) *
            (1 + additiveARoomExponentBound (additiveARoomData S))) =
        7 / 4 * (c' * (8 * additiveAChargeRadius (additiveARoomDenominator (additiveARoomData S))) ^
          (additiveARoomDenominator (additiveARoomData S) *
            (1 + additiveARoomExponentBound (additiveARoomData S)))) * P.profileRadius := by ring
    have h5 : 7 / 4 * (c' * (8 * additiveAChargeRadius (additiveARoomDenominator (additiveARoomData S))) ^
        (additiveARoomDenominator (additiveARoomData S) *
          (1 + additiveARoomExponentBound (additiveARoomData S)))) * P.profileRadius ≤
        7 / 4 * (1 / 2000) * P.profileRadius :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcpow (by norm_num)) hPpos.le
    have h3' : ‖y.2.1 j‖ * (8 * additiveAChargeRadius (additiveARoomDenominator (additiveARoomData S))) ^
        (additiveARoomDenominator (additiveARoomData S) *
          (1 + additiveARoomExponentBound (additiveARoomData S))) <
        7 / 4 * (1 / 2000) * P.profileRadius := by
      rw [h4] at h3
      exact lt_of_lt_of_le h3 h5
    exact (lt_of_le_of_lt h2 h3').trans hP_quarter
  have hlast_slot : ‖y.1‖ * (‖q‖ / ‖z‖) < 4 * (P.profileRadius / 2) := by
    have hqz : ‖q‖ / ‖z‖ ≤ 16 := by
      rw [div_le_iff₀ hz_pos]
      have h1 : ‖q‖ ≤ ‖Q‖ / 3 := by linarith [hK3]
      have h2 : (‖Q‖ : ℝ) / 3 ≤ 16 * (‖Q‖ / 32) := by linarith [hN0]
      have h3 : 16 * (‖Q‖ / 32) ≤ 16 * ‖z‖ := mul_le_mul_of_nonneg_left hznorm_lower (by norm_num)
      exact h1.trans (h2.trans h3)
    have _h1 : ‖y.1‖ * (‖q‖ / ‖z‖) ≤ ‖y.1‖ * 16 :=
      mul_le_mul_of_nonneg_left hqz (norm_nonneg _)
    have hmin : min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt ≤ P.profileRadius :=
      le_trans (min_le_left _ _) (min_le_left _ _)
    have _h2 : ‖y.1‖ < 7 / 4 * (c' * P.profileRadius) := by
      have : c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt ≤ c' * P.profileRadius :=
        mul_le_mul_of_nonneg_left hmin hc'.le
      have h1 : 7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt) ≤
          7 / 4 * (c' * P.profileRadius) := mul_le_mul_of_nonneg_left this (by norm_num)
      exact lt_of_lt_of_le hδr h1
    have _h3 : 7 / 4 * (c' * P.profileRadius) * 16 = 28 * (c' * P.profileRadius) := by ring
    have _h4 : 28 * (c' * P.profileRadius) ≤ 28 * (1 / 2000 * P.profileRadius) := by
      have : c' * P.profileRadius ≤ 1 / 2000 * P.profileRadius :=
        mul_le_mul_of_nonneg_right hc2 hPpos.le
      exact mul_le_mul_of_nonneg_left this (by norm_num)
    have _h5 : 28 * (1 / 2000 * P.profileRadius) < 4 * (P.profileRadius / 2) := by
      calc 28 * (1 / 2000 * P.profileRadius) = (28 * (1 / 2000 : ℝ)) * P.profileRadius := by ring
        _ < 2 * P.profileRadius := mul_lt_mul_of_pos_right (by norm_num) hPpos
        _ = 4 * (P.profileRadius / 2) := by ring
    have _h12 : ‖y.1‖ * (‖q‖ / ‖z‖) < 28 * (c' * P.profileRadius) := by
      have := _h1.trans_lt (mul_lt_mul_of_pos_right _h2 (by norm_num))
      rwa [_h3] at this
    exact (_h12.trans_le _h4).trans _h5
  have hformal : lateralFormalArguments L.geometry S upper ‖q‖ (2 * ‖Q‖)
      (passagePoint S (q, Q, y) z) ∈ formalSlowRoom S (P.profileRadius / 2) (P.parameterRadius / 2) := by
    simp only [formalSlowRoom, Set.mem_setOf_eq]
    refine ⟨?_, ?_⟩
    · rw [pi_norm_lt_iff (by positivity : (0 : ℝ) < 4 * (P.profileRadius / 2))]
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have hslot : lateralFormalArguments L.geometry S upper ‖q‖ (2 * ‖Q‖)
            (passagePoint S (q, Q, y) z) (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) =
            lateralSlowProfiles L.geometry S.slow upper ‖q‖ (2 * ‖Q‖)
              (passagePoint S (q, Q, y) z) (Fin.last S.slow.count) := by
          simp only [lateralFormalArguments, Fin.append_left]
        rw [hslot, last_slot_norm L.geometry S upper y hq0 hz_ne hlogq hlogz]
        exact hlast_slot
      · show ‖lateralFormalArguments L.geometry S upper ‖q‖ (2 * ‖Q‖)
            (passagePoint S (q, Q, y) z) (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 j))‖ <
          4 * (P.profileRadius / 2)
        have hslot : lateralFormalArguments L.geometry S upper ‖q‖ (2 * ‖Q‖)
            (passagePoint S (q, Q, y) z) (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 j)) =
            lateralSlowProfiles L.geometry S.slow upper ‖q‖ (2 * ‖Q‖)
              (passagePoint S (q, Q, y) z) (Fin.castAdd 1 j) := by
          simp only [lateralFormalArguments, Fin.append_left]
        rw [hslot]
        rcases lt_or_gt_of_ne (S.slow.nonzero j) with hj_neg | hj_pos
        · rw [castAdd_slot_norm_neg L.geometry S upper y j hj_neg hq0 hz_ne hlogq hlogz]
          exact hneg_slot j hj_neg
        · rw [castAdd_slot_norm_pos L.geometry S upper y j hj_pos hz_ne hQ0 hlogz]
          exact hpos_slot j hj_pos
    · have hpar : (fun i : Fin S.ordinaryDimension =>
          lateralFormalArguments L.geometry S upper ‖q‖ (2 * ‖Q‖)
            (passagePoint S (q, Q, y) z) (Fin.natAdd (S.slow.count + 1) i)) = y.2.2.2 := by
        funext i
        simp only [lateralFormalArguments, passagePoint, passageParameters, Fin.append_right]
      rw [hpar]
      have h1 : 7 / 4 * (c' * P.parameterRadius) < 4 * (P.parameterRadius / 2) := by
        have : c' * P.parameterRadius ≤ (1 / 2000) * P.parameterRadius :=
          mul_le_mul_of_nonneg_right hc2 hPparpos.le
        have hle : 7 / 4 * (c' * P.parameterRadius) ≤ 7 / 4 * ((1 / 2000) * P.parameterRadius) :=
          mul_le_mul_of_nonneg_left this (by norm_num)
        have hlt : 7 / 4 * ((1 / 2000 : ℝ) * P.parameterRadius) < 4 * (P.parameterRadius / 2) := by
          have : (7 / 4 : ℝ) * (1 / 2000) < 2 := by norm_num
          calc 7 / 4 * ((1 / 2000 : ℝ) * P.parameterRadius) = (7 / 4 * (1 / 2000 : ℝ)) * P.parameterRadius := by ring
            _ < 2 * P.parameterRadius := mul_lt_mul_of_pos_right this hPparpos
            _ = 4 * (P.parameterRadius / 2) := by ring
        exact lt_of_le_of_lt hle hlt
      exact lt_trans hηr h1
  exact ⟨hzpoly, hzside, hznorm_lower, hworking, hformal⟩

end Hilbert16.AdditiveA
