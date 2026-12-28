import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageExistence
import Hilbert16.AdditiveA.PassageRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.FormalRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerPointMem
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveExtendedPolygon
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
/-! # The inward path of the slow increment -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

private lemma incrNormExpNegMulLog {e : ℚ} {w : ℂ} (hw : w ≠ 0) :
    ‖Complex.exp (-((e : ℚ) : ℂ) * Complex.log w)‖ = ‖w‖ ^ (-(e : ℝ)) := by
  rw [Complex.norm_exp, Real.rpow_def_of_pos (norm_pos_iff.2 hw)]
  congr 1
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im,
    Complex.log_re]
  ring

private lemma incrPositivePower_cast (S : AdditiveASpec) (j : Fin S.slow.count)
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

private lemma incrSlot_norm_le {z q : ℂ} {N d : ℕ} {R M : ℝ} {e : ℚ} (hq : q ≠ 0) (hR : 0 < R)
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
  rw [norm_mul, norm_pow, incrNormExpNegMulLog hq, ← hkey]
  exact Real.rpow_le_rpow hX0 hXM he

private lemma incrExponent_abs_le_room (S : AdditiveASpec) (j : Fin S.slow.count) :
    |((S.slow.exponent j : ℚ) : ℝ)| ≤ (additiveARoomExponentBound (additiveARoomData S) : ℝ) := by
  have h1 : ⌈|((S.slow.exponent j : ℚ) : ℝ)|⌉₊ ≤ additiveARoomExponentBound (additiveARoomData S) :=
    Finset.single_le_sum (f := fun j : Fin S.slow.count => ⌈|((S.slow.exponent j : ℚ) : ℝ)|⌉₊)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  exact (Nat.le_ceil _).trans (by exact_mod_cast h1)

private lemma incrNormExpRatMul (A : ℂ) (w : ℚ) :
    ‖Complex.exp ((w : ℂ) * A)‖ = Real.exp ((w : ℝ) * A.re) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

private lemma incrLogRe {ℓ v : ℂ} (h : Complex.exp ℓ = v) : ℓ.re = Real.log ‖v‖ := by
  rw [← h, Complex.norm_exp, Real.log_exp]

private lemma incrNormLatNeg {ℓa ℓb : ℂ} {w : ℚ} (hw : (w : ℝ) < 0) (hab : ℓb.re ≤ ℓa.re) :
    ‖Complex.exp ((w : ℂ) * (ℓa - ℓb))‖ ≤ 1 := by
  rw [incrNormExpRatMul, Real.exp_le_one_iff, Complex.sub_re]
  nlinarith [mul_nonneg (neg_nonneg.2 hw.le) (sub_nonneg.2 hab)]

private lemma incrNormLatNonneg {ℓa ℓb : ℂ} {w : ℚ} (hw : 0 ≤ (w : ℝ)) {v : ℝ} (hv : 0 < v)
    (hla : ℓa.re = Real.log v) :
    ‖Complex.exp ((w : ℂ) * (if 0 < w then ℓa else ℓa - ℓb))‖ = v ^ (w : ℝ) := by
  split_ifs with h
  · rw [incrNormExpRatMul, hla, Real.rpow_def_of_pos hv]
    congr 1
    ring
  · have hw0 : w = 0 := le_antisymm (not_lt.1 h) (by exact_mod_cast hw)
    subst hw0
    simp

private lemma incrFactorNorm {w : ℚ} (hw : 0 ≤ (w : ℝ)) {s : ℝ} (hs : 0 < s) :
    ‖(if 0 < w then (((Real.rpow s (w : ℝ)) : ℝ) : ℂ) else 1)‖ = Real.rpow s (w : ℝ) := by
  split_ifs with h
  · rw [Complex.norm_real]
    exact Real.norm_of_nonneg (Real.rpow_nonneg hs.le _)
  · have hw0 : w = 0 := le_antisymm (not_lt.1 h) (by exact_mod_cast hw)
    subst hw0
    simp

private lemma incrMulBound {a b c : ℂ} {K t : ℝ} (hbc : ‖b‖ * ‖c‖ ≤ K) (ha : ‖a‖ * K ≤ t) :
    ‖a * b * c‖ ≤ t := by
  rw [norm_mul, norm_mul]
  calc ‖a‖ * ‖b‖ * ‖c‖ = ‖a‖ * (‖b‖ * ‖c‖) := by ring
    _ ≤ ‖a‖ * K := mul_le_mul_of_nonneg_left hbc (norm_nonneg _)
    _ ≤ t := ha

private lemma incrPolygonMem {factor slope obstacle tilt p R : ℝ} {upper : Bool} {w : ℂ}
    (hf : 8 < factor) (hs : 2 < slope) (hR : 0 < R) (hw : ‖w‖ < 2 * R)
    (hob : obstacle * p - tilt * |w.re| < (if upper then w.im else -w.im)) :
    w ∈ additivePolygon factor slope obstacle tilt p R upper := by
  have hre := Complex.abs_re_le_norm w
  have him := Complex.abs_im_le_norm w
  have hwR : |w.re| < 2 * R := lt_of_le_of_lt hre hw
  have hwI : |w.im| < 2 * R := lt_of_le_of_lt him hw
  have h8 : 8 * R < factor * R := by nlinarith
  have hX : 6 * R < factor * R - |w.re| := by linarith
  have hY : 12 * R < slope * (factor * R - |w.re|) := by
    nlinarith [mul_lt_mul_of_pos_right hs (by linarith : (0:ℝ) < factor * R - |w.re|)]
  refine ⟨?_, ?_, ?_, hob⟩
  · linarith [neg_abs_le w.re]
  · linarith [le_abs_self w.re]
  · linarith

private lemma incrPadding_le (L : AdditiveLateralGeometry) {upper : Bool} {q₀ R₀ : ℝ}
    (hth : L.threshold < q₀) (h4 : 4 * q₀ < R₀) (hq₀ : 0 < q₀) :
    L.padding ≤ L.tilt - L.obstacle := by
  by_contra hcon
  push_neg at hcon
  have hR := L.radial_room upper q₀ R₀ q₀ hth h4 ⟨le_refl q₀, by linarith⟩
  have hy0 : 0 < (L.tilt - L.obstacle) * q₀ :=
    mul_pos (by linarith [L.obstacle_small, L.obstacle_positive]) hq₀
  obtain ⟨w0, hre0, habs0, hval0⟩ : ∃ w0 : ℂ, w0.re = q₀ ∧ |w0.im| = (L.tilt - L.obstacle) * q₀ ∧
      (if upper then w0.im else -w0.im) = -((L.tilt - L.obstacle) * q₀) := by
    refine ⟨⟨q₀, if upper then -((L.tilt - L.obstacle) * q₀) else (L.tilt - L.obstacle) * q₀⟩,
      rfl, ?_, ?_⟩
    · cases upper <;> simp [abs_of_pos hy0]
    · cases upper <;> simp
  have hw0 : w0 ∈ Metric.ball (q₀ : ℂ) (L.padding * |q₀|) := by
    rw [Metric.mem_ball, Complex.dist_eq, abs_of_pos hq₀]
    have h1 := Complex.norm_le_abs_re_add_abs_im (w0 - (q₀ : ℂ))
    have h2 : (w0 - (q₀ : ℂ)).re = 0 := by simp [hre0]
    have h3 : (w0 - (q₀ : ℂ)).im = w0.im := by simp
    rw [h2, h3, abs_zero, zero_add, habs0] at h1
    have h4 : (L.tilt - L.obstacle) * q₀ < L.padding * q₀ := mul_lt_mul_of_pos_right hcon hq₀
    linarith
  have hpoly := hR.2 hw0
  simp only [additivePolygon, Set.mem_setOf_eq] at hpoly
  have hob := hpoly.2.2.2
  rw [hre0, abs_of_pos hq₀, hval0] at hob
  linarith

private lemma incrKey {T u : ℝ} (hT0 : 0 < T) (hT1 : T < 1 / 8) (huT : u < T / 4) :
    (1 + T) * ((T - u) / 2) < 63 / 65 * T - 2 * u := by
  nlinarith [mul_pos (sub_pos.2 huT) (show (0:ℝ) < 3 - T by linarith),
    mul_pos hT0 (show (0:ℝ) < 1 / 8 - T by linarith)]

private lemma incrSlackLower {T u x e N q₀ Q : ℝ} (hT0 : 0 < T) (hT1 : T < 1) (hu : 0 < u)
    (hx : 0 < x) (hN0 : 0 ≤ N) (hN : N ≤ x + |e|) (hlow : -(T / 64 * x) ≤ e)
    (hQN : Q ≤ 2 * N) (hq₀ : q₀ < Q) :
    (63 / 65 * T - 2 * u) * N ≤ e - u * q₀ + T * x := by
  have h1 : u * q₀ ≤ 2 * u * N := by
    nlinarith [mul_le_mul_of_nonneg_left hq₀.le hu.le, mul_le_mul_of_nonneg_left hQN hu.le]
  have hTN : 0 ≤ T * N := mul_nonneg hT0.le hN0
  rcases le_total 0 e with he | he
  · rw [abs_of_nonneg he] at hN
    have h2 : T * N ≤ e + T * x := by
      nlinarith [mul_le_mul_of_nonneg_left hN hT0.le, mul_nonneg (sub_nonneg.2 hT1.le) he]
    nlinarith
  · rw [abs_of_nonpos he] at hN
    have hx' : 64 * N ≤ 65 * x := by
      nlinarith [mul_le_mul_of_nonneg_right hT1.le hx.le]
    have h2 : 63 / 65 * (T * N) ≤ e + T * x := by
      nlinarith [mul_le_mul_of_nonneg_left hx' hT0.le]
    nlinarith

private lemma incrBallSubset (L : AdditiveLateralGeometry) {upper : Bool} {q₀ R₀ : ℝ} {ζ : ℂ}
    (hR0 : 0 < R₀) (hζR : ‖ζ‖ < R₀) (hζ0 : 0 < ζ.re) (hN : 0 < ‖ζ‖)
    (hpad : L.padding ≤ L.tilt - L.obstacle) (hT0 : 0 < L.tilt) (hT1 : L.tilt < 1 / 8)
    (hu : 0 < L.obstacle) (huT : L.obstacle < L.tilt / 4)
    (hslack : (63 / 65 * L.tilt - 2 * L.obstacle) * ‖ζ‖ ≤
      (if upper then ζ.im else -ζ.im) - L.obstacle * q₀ + L.tilt * ζ.re) :
    Metric.ball ζ (L.padding / 2 * ‖ζ‖) ⊆
      additivePolygon L.factor L.slope L.obstacle L.tilt q₀ R₀ upper := by
  intro w hw
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have hkey := incrKey hT0 hT1 huT
  have hρ : L.padding / 2 * ‖ζ‖ ≤ (L.tilt - L.obstacle) / 2 * ‖ζ‖ :=
    mul_le_mul_of_nonneg_right (by linarith) hN.le
  have hρle : (1 + L.tilt) * (L.padding / 2 * ‖ζ‖) <
      (63 / 65 * L.tilt - 2 * L.obstacle) * ‖ζ‖ := by
    have h1 := mul_le_mul_of_nonneg_left hρ (by linarith : (0:ℝ) ≤ 1 + L.tilt)
    have h2 := mul_lt_mul_of_pos_right hkey hN
    nlinarith
  have hρ1 : L.padding / 2 * ‖ζ‖ ≤ ‖ζ‖ :=
    mul_le_of_le_one_left hN.le (by linarith [L.padding_positive])
  have hwn : ‖w‖ - ‖ζ‖ ≤ ‖w - ζ‖ := norm_sub_norm_le w ζ
  have hwlt : ‖w‖ < 2 * R₀ := by linarith
  have hdre := abs_lt.1 (lt_of_le_of_lt (Complex.abs_re_le_norm (w - ζ)) hw)
  have hdim := abs_lt.1 (lt_of_le_of_lt (Complex.abs_im_le_norm (w - ζ)) hw)
  simp only [Complex.sub_re, Complex.sub_im] at hdre hdim
  obtain ⟨hre1, hre2⟩ := hdre
  obtain ⟨him1, him2⟩ := hdim
  have hwre : ζ.re - L.padding / 2 * ‖ζ‖ < |w.re| := by
    linarith [le_abs_self w.re]
  have hwim : (if upper then ζ.im else -ζ.im) - L.padding / 2 * ‖ζ‖ <
      (if upper then w.im else -w.im) := by
    cases upper <;> simp <;> linarith
  have hob : L.obstacle * q₀ - L.tilt * |w.re| < (if upper then w.im else -w.im) := by
    have h1 : L.tilt * (ζ.re - L.padding / 2 * ‖ζ‖) ≤ L.tilt * |w.re| :=
      mul_le_mul_of_nonneg_left hwre.le hT0.le
    nlinarith
  exact incrPolygonMem L.factor_large L.slope_large hR0 hwlt hob

private lemma incrLe_of_sq {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

private lemma incrPathQuad {t Q a : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hQ : 0 < Q) (ha : 0 < a)
    (haQ : a ≤ Q) :
    0 < Q + t * (a - Q) ∧ t * a ≤ Q + t * (a - Q) ∧
      (Q / 2) ^ 2 ≤ Q ^ 2 - 2 * t * (1 - t) * Q * (Q - a) ∧
      Q ^ 2 - 2 * t * (1 - t) * Q * (Q - a) ≤ Q ^ 2 := by
  have h1t : 0 ≤ 1 - t := by linarith
  have hQa : 0 ≤ Q - a := by linarith
  have hQP : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have hQP2 : t * (1 - t) * Q * (Q - a) ≤ 1 / 4 * (Q * (Q - a)) := by
    have := mul_le_mul_of_nonneg_right hQP (mul_nonneg hQ.le hQa)
    linarith
  have hP : 0 ≤ t * (1 - t) * Q * (Q - a) :=
    mul_nonneg (mul_nonneg (mul_nonneg ht0 h1t) hQ.le) hQa
  have haQ0 : 0 ≤ a * Q := (mul_pos ha hQ).le
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg h1t hQa]
  · nlinarith [mul_nonneg h1t hQ.le]
  · nlinarith [sq_nonneg Q, hQP2, haQ0]
  · linarith

/-- On the domain of the inner factors, the real segment between `‖q‖` and `R` and the segment from `‖q‖` to `q` consist of working
points of the formal rooms (inner clock `q/2`, amplitudes of the inner point) whose lateral formal arguments lie in the room of the
formal slope primitive, on the principal side of the polygon, at modulus at least `‖q‖/2`.
Proof sketch: as `innerPoint_working` (InnerPointWorking.lean) for the endpoint moving along the path: real points `s` between `R` and
`‖q‖` (`< R₀`: `‖q‖ < 2 R ≤ R₀` or `‖q‖ ≤ R₀/... `; `R < R₀`), points of the segment `[‖q‖, q]` (re `> 0`, modulus `≥ ‖q‖/√2`: the angle
between `‖q‖` and `q` is below `π/2`). Profiles at `ζ`: positive `‖χ‖ ‖z‖^{d e} (‖ζ‖/‖q‖)^e ≤ ‖χ‖ (‖z‖^d max(R, ‖q‖)/‖q‖)^e ≤ ‖χ‖ 128^e`
(cap) or `≤ ‖χ‖ (2 r)^{d e} 2^e`; negative `‖χ‖ (‖q‖/‖ζ‖)^{|e|} ≤ ‖χ‖ 2^{|e|}`; correction `2 ‖δ‖`; core fraction. Padding ball: distance to
the obstacle line `≥ (tilt/2) ‖ζ‖`, to the outer edges `≥ ‖ζ‖`. Source: `06-additive.tex:851–948`. -/
theorem incrPath_geometry {S : AdditiveASpec}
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
      InnerAdmissible L q q₀ R₀ → (R₀ ≤ 2 * R ∨ R₀ ≤ 4 * ‖q‖) → R < R₀ → ‖q‖ < R₀ →
      ∀ ζ : ℂ, ((∃ s ∈ Set.uIcc R ‖q‖, ζ = (s : ℂ)) ∨ (∃ t ∈ Icc (0 : ℝ) 1, ζ = (‖q‖ : ℂ) + (t : ℂ) * (q - ‖q‖))) →
        ζ ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt q₀ R₀ upper ∧
        0 < ζ.re ∧ ‖q‖ / 2 ≤ ‖ζ‖ ∧
        additiveAWorkingPoint L A.formal.profileRadius A.formal.parameterRadius upper q₀ R₀
          (q / 2, ζ, innerAmplitudes S q z (additiveAComplexBoundedCLM C w)) ∧
        lateralFormalArguments L.geometry S upper q₀ R₀ (q / 2, ζ, innerAmplitudes S q z (additiveAComplexBoundedCLM C w)) ∈
          formalSlowRoom S (P.profileRadius / 2) (P.parameterRadius / 2) := by
  intro d r room R q₀ R₀ q z w hz hw hadm hcap hRR hQR ζ hζ
  have hmain := innerPoint_mem P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper false 0 R R q₀ R₀ q z w
    hz hw hadm hcap
  obtain ⟨hqin, hRq, hzr, hzd⟩ : q ∈ additiveInnerRoom θ₀ α₀ upper ∧ ‖q‖ < 2 * R ∧
      ‖z‖ < 2 * r ∧ ‖z‖ ^ d * R < 128 * ‖q‖ := hz
  obtain ⟨hθq, hyq⟩ : θ₀ < q.re ∧ -(α₀ * q.re) < (if upper then q.im else -q.im) := hqin
  obtain ⟨hthr, hq4, hqq₀, h4⟩ : L.geometry.threshold < q₀ ∧ ‖q‖ / 4 < q₀ ∧ q₀ < ‖q‖ ∧
      4 * q₀ < R₀ := hadm
  have hthr1 : (1 : ℝ) < L.geometry.threshold := L.geometry.threshold_large
  have hq₀ : 0 < q₀ := by linarith
  have hq_re : 0 < q.re := by linarith [le_max_left 1 L.geometry.threshold]
  have hqpos : 0 < ‖q‖ := by linarith
  have hqne : q ≠ 0 := norm_pos_iff.1 hqpos
  have hR0 : 0 < R₀ := by linarith
  have hmem : q / 2 ∈ L.geometry.innerRoom upper q₀ R₀ := by
    have h := hmain.1
    simp only [additiveAParameterDomain, innerPoint, Set.mem_setOf_eq] at h
    exact h.1
  have hT0 : 0 < L.geometry.tilt := L.geometry.tilt_positive
  have hT1 : L.geometry.tilt < 1 / 8 := L.geometry.tilt_small
  have hT1' : L.geometry.tilt < 1 := by linarith
  have hu0 : 0 < L.geometry.obstacle := L.geometry.obstacle_positive
  have huT : L.geometry.obstacle < L.geometry.tilt / 4 := L.geometry.obstacle_small
  have hpad : L.geometry.padding ≤ L.geometry.tilt - L.geometry.obstacle :=
    incrPadding_le L.geometry (upper := upper) hthr h4 hq₀
  have hd1 : 1 ≤ d := additiveASlowDenominator_pos S
  have hr_def : r = 16 * (d : ℝ) + 32 := rfl
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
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
    rw [hEdef]; exact incrExponent_abs_le_room S j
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
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt :=
    ⟨_, rfl⟩
  have hm_pos : 0 < m := by
    rw [hmdef]
    exact lt_min (lt_min P.profileRadius_positive A.formal.fiberRadius_positive)
      L.geometry.tilt_positive
  have hm_P : m ≤ P.profileRadius := by
    rw [hmdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hw' : additiveAComplexBoundedCLM C w ∈ additiveABoundedBox S
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius)) := hw.1
  rw [← hmdef] at hw'
  set y := additiveAComplexBoundedCLM C w with hydef
  simp only [additiveABoundedBox, Set.mem_setOf_eq] at hw'
  obtain ⟨hδ, hχ, -, hη⟩ := hw'
  have hχj : ∀ j : Fin S.slow.count, ‖y.2.1 j‖ < 7 / 4 * (c' * m) := fun j =>
    (norm_le_pi_norm y.2.1 j).trans_lt hχ
  have hzM : ‖z‖ ^ d * R₀ ≤ M * ‖q‖ := by
    rcases hcap with h | h
    · have h1 : ‖z‖ ^ d * R₀ ≤ ‖z‖ ^ d * (2 * R) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      have h3 : 256 * ‖q‖ ≤ M * ‖q‖ := mul_le_mul_of_nonneg_right hM256 (norm_nonneg q)
      linarith
    · have h1 : ‖z‖ ^ d * R₀ ≤ ‖z‖ ^ d * (4 * ‖q‖) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      have h2 : ‖z‖ ^ d ≤ (2 * r) ^ d := pow_le_pow_left₀ (norm_nonneg z) hzr.le d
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
        mul_le_mul_of_nonneg_right h4' (norm_nonneg q)
      rw [hMdef]
      linarith
  have hpos_bound : ∀ (j : Fin S.slow.count) (s : ℝ), 0 < s → ‖z‖ ^ d * s ≤ M * ‖q‖ →
      0 ≤ S.slow.exponent j →
      ‖z ^ innerPositivePower S j * Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q)‖ *
        s ^ ((S.slow.exponent j : ℚ) : ℝ) ≤ K := by
    intro j s hs hzs hj
    have hjR : (0 : ℝ) ≤ ((S.slow.exponent j : ℚ) : ℝ) := Rat.cast_nonneg.2 hj
    have hsl := incrSlot_norm_le (N := innerPositivePower S j) (d := d) (R := s) (M := M)
      (e := S.slow.exponent j) hqne hs hjR (incrPositivePower_cast S j hj) hzs
    have hle : ((S.slow.exponent j : ℚ) : ℝ) ≤ (E : ℝ) := (le_abs_self _).trans (hEb j)
    have hMe : M ^ ((S.slow.exponent j : ℚ) : ℝ) ≤ K := by
      rw [hKdef, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hM1 hle
    exact hsl.trans hMe
  have hneg_bound : ∀ j : Fin S.slow.count, S.slow.exponent j < 0 →
      ‖Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log 2)‖ ≤ K := by
    intro j _
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [incrNormExpNegMulLog (e := S.slow.exponent j) (w := 2) two_ne_zero, h2]
    have hneg : -((S.slow.exponent j : ℚ) : ℝ) ≤ (E : ℝ) := by
      linarith [neg_le_abs ((S.slow.exponent j : ℚ) : ℝ), hEb j]
    calc (2 : ℝ) ^ (-((S.slow.exponent j : ℚ) : ℝ)) ≤ (2 : ℝ) ^ (E : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hneg
      _ = (2 : ℝ) ^ E := Real.rpow_natCast 2 E
      _ ≤ M ^ E := pow_le_pow_left₀ (by norm_num) (by linarith) E
      _ = K := hKdef.symm
  have hχK : ∀ j : Fin S.slow.count, ‖y.2.1 j‖ * K ≤ m / 500 := fun j => by
    have h1 := mul_le_mul_of_nonneg_right (hχj j).le hK0
    have h2 : m * (c' * K) ≤ m * (1 / 2000) := mul_le_mul_of_nonneg_left hcK hm_pos.le
    linarith
  have hδK : 2 * ‖y.1‖ ≤ m / 500 := by
    have hc'm : 0 ≤ c' * m := (mul_pos hc' hm_pos).le
    have h1 : c' * m ≤ c' * m * K := le_mul_of_one_le_right hc'm hK1
    have h2 : m * (c' * K) ≤ m * (1 / 2000) := mul_le_mul_of_nonneg_left hcK hm_pos.le
    linarith
  have hamp_gen : ∀ j : Fin S.slow.count,
      innerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 j)) =
        y.2.1 j * (if S.slow.exponent j < 0 then
          Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log 2)
        else z ^ innerPositivePower S j *
          Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q)) := fun j => by
    simp [innerAmplitudes]
  have hwj_all : ∀ j : Fin S.slow.count,
      additiveSlowWeight S.slow (Fin.castAdd 1 j) = S.slow.exponent j := fun j => by
    simp [additiveSlowWeight]
  have hlt_prof : m / 500 < A.formal.profileRadius := by
    linarith [P.profile_inside, P.profileRadius_positive, hm_P]
  have hbox_f : ∀ i : Fin (S.slow.count + 1),
      ‖innerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension i) *
        (if 0 < additiveSlowWeight S.slow i then
          (((Real.rpow R₀ (additiveSlowWeight S.slow i : ℝ)) : ℝ) : ℂ) else 1)‖ ≤ m / 500 := by
    intro i
    induction i using Fin.addCases with
    | left j =>
      rw [hamp_gen j, hwj_all j]
      refine incrMulBound ?_ (hχK j)
      rcases lt_or_ge (S.slow.exponent j) 0 with he | he
      · rw [if_pos he, if_neg (not_lt.2 he.le), norm_one, mul_one]
        exact hneg_bound j he
      · rw [if_neg (not_lt.2 he), incrFactorNorm (Rat.cast_nonneg.2 he) hR0]
        exact hpos_bound j R₀ hR0 hzM he
    | right k =>
      obtain rfl : k = 0 := Subsingleton.elim _ _
      have hw_last : additiveSlowWeight S.slow (Fin.natAdd S.slow.count 0) = -1 := by
        simp [additiveSlowWeight]
      have hamp : innerAmplitudes S q z y
          (Fin.castAdd S.ordinaryDimension (Fin.natAdd S.slow.count 0)) = 2 * y.1 := by
        simp [innerAmplitudes]
      rw [hamp, hw_last, if_neg (show ¬ ((0 : ℚ) < -1) by norm_num), mul_one, norm_mul]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2]
      exact hδK
  have hprof_f : ‖(fun i : Fin (S.slow.count + 1) =>
      innerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension i) *
        (if 0 < additiveSlowWeight S.slow i then
          (((Real.rpow R₀ (additiveSlowWeight S.slow i : ℝ)) : ℝ) : ℂ) else 1))‖ <
        A.formal.profileRadius :=
    (pi_norm_lt_iff A.formal.profileRadius_positive).2
      (fun i => lt_of_le_of_lt (hbox_f i) hlt_prof)
  have hηP : ‖y.2.2.2 - complexify S.parameterCenter‖ < P.parameterRadius := by
    have h1 : c' * P.parameterRadius ≤ (1 / 2000) * P.parameterRadius :=
      mul_le_mul_of_nonneg_right hc'small P.parameterRadius_positive.le
    linarith [P.parameterRadius_positive]
  have hpar_eq : (fun i : Fin S.ordinaryDimension =>
      innerAmplitudes S q z y (Fin.natAdd (S.slow.count + 1) i)) = y.2.2.2 := by
    funext i
    simp [innerAmplitudes]
  have hpar_f : ‖(fun i : Fin S.ordinaryDimension =>
      innerAmplitudes S q z y (Fin.natAdd (S.slow.count + 1) i)) -
        complexify S.parameterCenter‖ < A.formal.parameterRadius := by
    rw [hpar_eq]
    linarith [P.parameter_inside, P.parameterRadius_positive]
  -- the inner path
  have hζfacts : 0 < ζ.re ∧ ‖q‖ / 2 ≤ ‖ζ‖ ∧ ‖ζ‖ < R₀ ∧
      -(L.geometry.tilt / 64 * ζ.re) ≤ (if upper then ζ.im else -ζ.im) := by
    rcases hζ with ⟨s, hs, hζs⟩ | ⟨t, ht, hζt⟩
    · obtain ⟨hs1, hs2⟩ : ‖q‖ / 2 ≤ s ∧ s < R₀ := by
        rcases Set.mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
      have hs0 : 0 < s := by linarith
      have hnorm : ‖ζ‖ = s := by
        rw [hζs, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      have hre : ζ.re = s := by rw [hζs, Complex.ofReal_re]
      have him : ζ.im = 0 := by rw [hζs, Complex.ofReal_im]
      rw [hnorm, hre, him]
      refine ⟨hs0, hs1, hs2, ?_⟩
      have hpos := mul_pos (div_pos L.geometry.tilt_positive (by norm_num : (0:ℝ) < 64)) hs0
      cases upper <;> simp <;> linarith
    · have ht0 : 0 ≤ t := ht.1
      have ht1 : t ≤ 1 := ht.2
      have hre : ζ.re = ‖q‖ + t * (q.re - ‖q‖) := by
        rw [hζt]
        simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      have him : ζ.im = t * q.im := by
        rw [hζt]
        simp only [Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.sub_re,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      have hQa : q.re ≤ ‖q‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm q)
      have hqa0 : 0 ≤ ‖q‖ - q.re := by linarith
      have hQ2 : ‖q‖ ^ 2 = q.re ^ 2 + q.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hn2 : ‖ζ‖ ^ 2 = ‖q‖ ^ 2 - 2 * t * (1 - t) * ‖q‖ * (‖q‖ - q.re) := by
        have h1 : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        have hb2 : q.im ^ 2 = ‖q‖ ^ 2 - q.re ^ 2 := by linarith
        rw [h1, hre, him, mul_pow, hb2]; ring
      obtain ⟨hx1, hx2, hx3, hx4⟩ := incrPathQuad ht0 ht1 hqpos hq_re hQa
      have hxpos : 0 < ζ.re := by rw [hre]; exact hx1
      have hxa : t * q.re ≤ ζ.re := by rw [hre]; exact hx2
      have hzle : ‖ζ‖ ^ 2 ≤ ‖q‖ ^ 2 := by rw [hn2]; exact hx4
      have hzge : (‖q‖ / 2) ^ 2 ≤ ‖ζ‖ ^ 2 := by rw [hn2]; exact hx3
      have hzn : 0 ≤ ‖ζ‖ := norm_nonneg ζ
      have hzQ : ‖ζ‖ ≤ ‖q‖ := incrLe_of_sq hqpos.le hzle
      have hzlo : ‖q‖ / 2 ≤ ‖ζ‖ := incrLe_of_sq hzn hzge
      refine ⟨hxpos, hzlo, lt_of_le_of_lt hzQ hQR, ?_⟩
      have hE : (if upper then ζ.im else -ζ.im) = t * (if upper then q.im else -q.im) := by
        cases upper <;> simp [him, mul_neg]
      have hα : α₀ * (t * q.re) ≤ L.geometry.tilt / 64 * (t * q.re) :=
        mul_le_mul_of_nonneg_right hα₀t (mul_nonneg ht0 hq_re.le)
      have hT' : L.geometry.tilt / 64 * (t * q.re) ≤ L.geometry.tilt / 64 * ζ.re :=
        mul_le_mul_of_nonneg_left hxa (div_nonneg hT0.le (by norm_num))
      have hE' : t * (-(α₀ * q.re)) ≤ t * (if upper then q.im else -q.im) :=
        mul_le_mul_of_nonneg_left hyq.le ht0
      rw [hE]
      linarith
  obtain ⟨hζ0, hζN, hζR, hζlow⟩ := hζfacts
  have hζnpos : 0 < ‖ζ‖ := by linarith
  have hNle : ‖ζ‖ ≤ ζ.re + |(if upper then ζ.im else -ζ.im)| := by
    have habs : |(if upper then ζ.im else -ζ.im)| = |ζ.im| := by
      cases upper <;> simp
    rw [habs]
    have h := Complex.norm_le_abs_re_add_abs_im ζ
    rw [abs_of_pos hζ0] at h
    exact h
  have hslack := incrSlackLower hT0 hT1' hu0 hζ0 (norm_nonneg ζ) hNle hζlow
    (by linarith : ‖q‖ ≤ 2 * ‖ζ‖) hqq₀
  have hball := incrBallSubset L.geometry hR0 hζR hζ0 hζnpos hpad hT0 hT1 hu0 huT hslack
  have hζpoly : ζ ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
      L.geometry.tilt q₀ R₀ upper :=
    hball (Metric.mem_ball_self (mul_pos (half_pos L.geometry.padding_positive) hζnpos))
  -- the lateral logarithm at the endpoints
  have hexp : ∀ v : ℂ, v ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
      L.geometry.tilt q₀ R₀ upper → Complex.exp (L.geometry.logarithm upper q₀ R₀ v) = v := by
    intro v hv
    refine L.geometry.exponential upper q₀ R₀ v hthr h4 ?_
    unfold additiveExtendedPolygon
    exact Or.inl (Or.inl hv)
  have hhalfpoly : q / 2 ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
      L.geometry.tilt q₀ R₀ upper := by
    have h := hmem
    simp only [AdditiveLateralGeometry.innerRoom, Set.mem_setOf_eq] at h
    exact h.1
  have hlogζ : (L.geometry.logarithm upper q₀ R₀ ζ).re = Real.log ‖ζ‖ :=
    incrLogRe (hexp ζ hζpoly)
  have hnh : ‖q / 2‖ = ‖q‖ / 2 := by rw [norm_div]; norm_num
  have hlogh : (L.geometry.logarithm upper q₀ R₀ (q / 2)).re = Real.log (‖q‖ / 2) := by
    rw [incrLogRe (hexp (q / 2) hhalfpoly), hnh]
  have hle : (L.geometry.logarithm upper q₀ R₀ (q / 2)).re ≤
      (L.geometry.logarithm upper q₀ R₀ ζ).re := by
    rw [hlogζ, hlogh]
    exact Real.log_le_log (by linarith) hζN
  have hzζ : ‖z‖ ^ d * ‖ζ‖ ≤ M * ‖q‖ :=
    le_trans (mul_le_mul_of_nonneg_left hζR.le (by positivity)) hzM
  -- the lateral formal room
  have hlat_cast : ∀ i : Fin (S.slow.count + 1),
      ‖lateralFormalArguments L.geometry S upper q₀ R₀ (q / 2, ζ, innerAmplitudes S q z y)
        (Fin.castAdd S.ordinaryDimension i)‖ ≤ m / 500 := by
    intro i
    induction i using Fin.addCases with
    | left j =>
      have hLFA : lateralFormalArguments L.geometry S upper q₀ R₀ (q / 2, ζ, innerAmplitudes S q z y)
          (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 j)) =
          innerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 j)) *
            Complex.exp (((S.slow.exponent j : ℚ) : ℂ) *
              (if 0 < S.slow.exponent j then L.geometry.logarithm upper q₀ R₀ ζ
                else L.geometry.logarithm upper q₀ R₀ ζ -
                  L.geometry.logarithm upper q₀ R₀ (q / 2))) := by
        simp only [lateralFormalArguments, lateralSlowProfiles, Fin.append_left, hwj_all j]
      rw [hLFA, hamp_gen j]
      refine incrMulBound ?_ (hχK j)
      rcases lt_or_ge (S.slow.exponent j) 0 with he | he
      · rw [if_pos he, if_neg (not_lt.2 he.le)]
        calc _ ≤ K * 1 := mul_le_mul (hneg_bound j he)
              (incrNormLatNeg (by exact_mod_cast he) hle) (norm_nonneg _) hK0
          _ = K := mul_one K
      · rw [if_neg (not_lt.2 he),
          incrNormLatNonneg (ℓb := L.geometry.logarithm upper q₀ R₀ (q / 2))
            (Rat.cast_nonneg.2 he) hζnpos hlogζ]
        exact hpos_bound j ‖ζ‖ hζnpos hzζ he
    | right k =>
      obtain rfl : k = 0 := Subsingleton.elim _ _
      have hw_last : additiveSlowWeight S.slow (Fin.natAdd S.slow.count 0) = -1 := by
        simp [additiveSlowWeight]
      have hamp : innerAmplitudes S q z y
          (Fin.castAdd S.ordinaryDimension (Fin.natAdd S.slow.count 0)) = 2 * y.1 := by
        simp [innerAmplitudes]
      have hF : ‖Complex.exp (((-1 : ℚ) : ℂ) *
          (L.geometry.logarithm upper q₀ R₀ ζ - L.geometry.logarithm upper q₀ R₀ (q / 2)))‖ ≤ 1 :=
        incrNormLatNeg (by norm_num) hle
      have hval : lateralFormalArguments L.geometry S upper q₀ R₀ (q / 2, ζ, innerAmplitudes S q z y)
          (Fin.castAdd S.ordinaryDimension (Fin.natAdd S.slow.count 0)) =
          2 * y.1 * Complex.exp (((-1 : ℚ) : ℂ) *
            (L.geometry.logarithm upper q₀ R₀ ζ - L.geometry.logarithm upper q₀ R₀ (q / 2))) := by
        simp only [lateralFormalArguments, lateralSlowProfiles, Fin.append_left]
        rw [hw_last, if_neg (show ¬ ((0 : ℚ) < -1) by norm_num), hamp]
      rw [hval, norm_mul]
      refine (mul_le_mul_of_nonneg_left hF (norm_nonneg _)).trans ?_
      rw [mul_one, norm_mul]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2]
      exact hδK
  have hpar_lat : (fun i : Fin S.ordinaryDimension =>
      lateralFormalArguments L.geometry S upper q₀ R₀ (q / 2, ζ, innerAmplitudes S q z y)
        (Fin.natAdd (S.slow.count + 1) i)) = y.2.2.2 := by
    funext i
    simp [lateralFormalArguments, innerAmplitudes]
  have hlat_mem : lateralFormalArguments L.geometry S upper q₀ R₀
      (q / 2, ζ, innerAmplitudes S q z y) ∈
      formalSlowRoom S (P.profileRadius / 2) (P.parameterRadius / 2) := by
    simp only [formalSlowRoom, Set.mem_setOf_eq]
    refine ⟨?_, ?_⟩
    · exact (pi_norm_lt_iff (by linarith [P.profileRadius_positive])).2
        (fun i => lt_of_le_of_lt (hlat_cast i) (by linarith [hm_P, P.profileRadius_positive]))
    · rw [hpar_lat]
      linarith [hηP, P.parameterRadius_positive]
  -- the working point
  have hwp : additiveAWorkingPoint L A.formal.profileRadius A.formal.parameterRadius upper q₀ R₀
      (q / 2, ζ, innerAmplitudes S q z y) := by
    unfold additiveAWorkingPoint
    refine ⟨?_, hζpoly, hball⟩
    unfold additiveAParameterDomain
    simp only [Set.mem_setOf_eq]
    refine ⟨hmem, ?_, ?_⟩
    · unfold AdditiveLateralGeometry.domain additiveExtendedPolygon
      exact Or.inl (Or.inl hζpoly)
    · unfold radialProfileBox
      simp only [Set.mem_setOf_eq]
      exact ⟨hprof_f, hpar_f⟩
  exact ⟨hζpoly, hζ0, hζN, hwp, hlat_mem⟩

end Hilbert16.AdditiveA
