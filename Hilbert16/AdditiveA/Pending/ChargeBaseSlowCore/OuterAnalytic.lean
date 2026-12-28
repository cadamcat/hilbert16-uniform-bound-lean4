import Hilbert16.AdditiveA.ChargeBaseDefs
import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.AdditiveA.PassageExistence
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveA.PassageRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.FormalRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.OuterArguments
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # Analyticity of the outer endpoint in the small arguments -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

private lemma outerEndpoint_abs_log_le {t x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2)
    (h1 : 1 - x ≤ t) (h2 : t ≤ 1 + x) : |Real.log t| ≤ 2 * x := by
  have htpos : 0 < t := by linarith
  have hup : Real.log t ≤ x := by
    have := Real.log_le_sub_one_of_pos htpos
    linarith
  have hlow : 1 - t⁻¹ ≤ Real.log t := Real.one_sub_inv_le_log_of_pos htpos
  have hinvpos : 0 < t⁻¹ := inv_pos.2 htpos
  have hinv : t⁻¹ ≤ 1 + 2 * x := by
    have hmul : t⁻¹ * t = 1 := inv_mul_cancel₀ htpos.ne'
    nlinarith [mul_nonneg hinvpos.le (sub_nonneg.2 h1),
      mul_nonneg hx0 (by linarith : (0 : ℝ) ≤ 1 - 2 * x)]
  rw [abs_le]
  constructor <;> linarith

private lemma outerEndpoint_norm_cpow_le {z : ℂ} {x E e : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2)
    (h1 : 1 - x ≤ ‖z‖) (h2 : ‖z‖ ≤ 1 + x) (he : |e| ≤ E) :
    ‖z ^ (e : ℂ)‖ ≤ Real.exp (2 * x * E) := by
  rw [Complex.norm_cpow_real, Real.rpow_def_of_pos (by linarith)]
  apply Real.exp_le_exp.2
  have hlog := outerEndpoint_abs_log_le hx0 hx h1 h2
  have h3 : |Real.log ‖z‖| * |e| ≤ 2 * x * E :=
    mul_le_mul hlog he (abs_nonneg _) (by linarith)
  calc Real.log ‖z‖ * e ≤ |Real.log ‖z‖ * e| := le_abs_self _
    _ = |Real.log ‖z‖| * |e| := abs_mul _ _
    _ ≤ 2 * x * E := h3

private lemma outerEndpoint_neg_power_le (q : ℚ) (d E : ℕ) (hdvd : q.den ∣ d)
    (hq : -q ≤ (E : ℚ)) : (-q * (d : ℚ)).num.toNat ≤ d * E := by
  obtain ⟨k, hk⟩ := hdvd
  have hcast : -q * (d : ℚ) = ((-q.num * (k : ℤ) : ℤ) : ℚ) := by
    rw [hk]
    push_cast
    have hmd := Rat.mul_den_eq_num q
    linear_combination (-(k : ℚ)) * hmd
  rw [hcast, Rat.num_intCast, Int.toNat_le]
  have hle : (-q * (d : ℚ)) ≤ ((d * E : ℕ) : ℚ) := by
    have hd0 : (0 : ℚ) ≤ d := by positivity
    push_cast
    nlinarith
  rw [hcast] at hle
  exact_mod_cast hle

private lemma outerEndpoint_analyticAt_coord {n : ℕ} (j : Fin n) {x : Fin n → ℂ} :
    AnalyticAt ℂ (fun v : Fin n → ℂ => v j) x :=
  (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt x

private lemma outerEndpoint_exp_le_two {t : ℝ} (ht : t ≤ 1 / 2) : Real.exp t ≤ 2 := by
  have hE : 0 < Real.exp t := Real.exp_pos t
  have h1 : -t + 1 ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have h2 : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add]
    simp
  have h3 : Real.exp t * (-t + 1) ≤ Real.exp t * Real.exp (-t) :=
    mul_le_mul_of_nonneg_left h1 hE.le
  have h4 : Real.exp t * (1 / 2) ≤ Real.exp t * (-t + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hE.le
  linarith

private lemma outerEndpoint_small (c m R : ℝ) (d E : ℕ) (hc : 0 < c)
    (hm8 : m ≤ 1 / 8) (hR : 2 ≤ R) (hd : 1 ≤ d) (hcore : c * R ^ (d * (1 + E)) ≤ 1 / 2000)
    {y1 : ℝ} (hy : y1 < 7 / 4 * (c * m)) :
    y1 * R ^ d < 7 / 64000 ∧ y1 * R ^ d * E ≤ 7 / 64000 := by
  have hR0 : 0 < R := by linarith
  have hT1 : (1 : ℝ) ≤ R ^ (d * E) := one_le_pow₀ (by linarith)
  have hET : (E : ℝ) ≤ R ^ (d * E) := by
    have h1 : E ≤ d * E := le_mul_of_one_le_left (Nat.zero_le _) hd
    have h2 : (E : ℝ) < 2 ^ E := by exact_mod_cast Nat.lt_two_pow_self
    have h3 : (2 : ℝ) ^ E ≤ R ^ E := pow_le_pow_left₀ (by norm_num) hR E
    have h4 : R ^ E ≤ R ^ (d * E) := pow_le_pow_right₀ (by linarith) h1
    linarith
  have hpow : R ^ (d * (1 + E)) = R ^ d * R ^ (d * E) := by
    rw [show d * (1 + E) = d + d * E by ring, pow_add]
  have hRd0 : 0 < R ^ d := pow_pos hR0 d
  have hKd0 : 0 ≤ c * R ^ d := (mul_pos hc hRd0).le
  have hcK : c * R ^ d * R ^ (d * E) = c * R ^ (d * (1 + E)) := by rw [hpow]; ring
  have hKd1 : c * R ^ d ≤ 1 / 2000 := by
    have : c * R ^ d ≤ c * R ^ d * R ^ (d * E) := le_mul_of_one_le_right hKd0 hT1
    linarith
  have hKdE : c * R ^ d * E ≤ 1 / 2000 := by
    have : c * R ^ d * E ≤ c * R ^ d * R ^ (d * E) := mul_le_mul_of_nonneg_left hET hKd0
    linarith
  have hy' : y1 * R ^ d < 7 / 4 * (m * (c * R ^ d)) := by
    have := mul_lt_mul_of_pos_right hy hRd0
    linarith
  have hmK : m * (c * R ^ d) ≤ 1 / 8 * (c * R ^ d) := mul_le_mul_of_nonneg_right hm8 hKd0
  have hmKE : m * (c * R ^ d) * E ≤ 1 / 8 * (c * R ^ d) * E :=
    mul_le_mul_of_nonneg_right hmK (Nat.cast_nonneg E)
  constructor
  · linarith
  · have h2 : y1 * R ^ d * E ≤ 7 / 4 * (m * (c * R ^ d)) * E :=
      mul_le_mul_of_nonneg_right hy'.le (Nat.cast_nonneg E)
    linarith

private lemma outerEndpoint_mem_room {a b : ℂ} (ha : ‖a‖ < 1 / 64) (hb : ‖b‖ < 1 / 2) :
    ((1 : ℂ), a, 1 - b) ∈ inverseActionRoom := by
  show ‖a‖ < 1 / 64 ∧ ‖(1 : ℂ)‖ / 2 < ‖1 - b‖ ∧
    -(‖1 - b‖ * ‖(1 : ℂ)‖ / 2) < ((1 - b) * starRingEnd ℂ 1).re
  have h1 : 1 - ‖b‖ ≤ ‖1 - b‖ := by
    have := norm_sub_norm_le (1 : ℂ) b
    rwa [norm_one] at this
  have h2 := Complex.re_le_norm b
  have h3 : 0 ≤ ‖1 - b‖ := norm_nonneg _
  simp only [norm_one, map_one, mul_one, Complex.sub_re, Complex.one_re]
  refine ⟨ha, ?_, ?_⟩
  · linarith
  · linarith

private lemma outerEndpoint_unit_bound {a b : ℂ} {u : ℝ} (ha : ‖a‖ ≤ u) (hb : ‖b‖ ≤ u)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 16) (hmem : ((1 : ℂ), a, 1 - b) ∈ inverseActionRoom) :
    ‖inverseAction ((1 : ℂ), a, 1 - b) - 1‖ ≤ 18 * u := by
  have hspec : ‖inverseAction ((1 : ℂ), a, 1 - b) - (1 - b)‖ ≤ 16 * ‖a‖ * ‖1 - b‖ :=
    (inverseAction_spec.2 _ hmem).2.1
  have hb1 : ‖1 - b‖ ≤ 1 + u := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have h2 : 16 * ‖a‖ * ‖1 - b‖ ≤ 16 * u * (1 + u) :=
    mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hb1 (norm_nonneg _) (by linarith)
  have hsplit : inverseAction ((1 : ℂ), a, 1 - b) - 1 =
      (inverseAction ((1 : ℂ), a, 1 - b) - (1 - b)) - b := by ring
  rw [hsplit]
  calc ‖(inverseAction ((1 : ℂ), a, 1 - b) - (1 - b)) - b‖
      ≤ ‖inverseAction ((1 : ℂ), a, 1 - b) - (1 - b)‖ + ‖b‖ := norm_sub_le _ _
    _ ≤ 16 * u * (1 + u) + u := add_le_add (hspec.trans h2) hb
    _ ≤ 18 * u := by nlinarith [mul_nonneg hu0 (by linarith : (0 : ℝ) ≤ 1 / 16 - u)]

private lemma outerEndpoint_norm_bounds {z : ℂ} {x : ℝ} (h : ‖z - 1‖ ≤ x) :
    1 - x ≤ ‖z‖ ∧ ‖z‖ ≤ 1 + x := by
  have h1 : |‖z‖ - ‖(1 : ℂ)‖| ≤ ‖z - 1‖ := abs_norm_sub_norm_le z 1
  rw [norm_one] at h1
  have h2 := abs_le.1 (h1.trans h)
  constructor <;> linarith [h2.1, h2.2]

private lemma outerEndpoint_mem_slit {z : ℂ} {x : ℝ} (h : ‖z - 1‖ ≤ x) (hx : x < 1) :
    z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have h1 := (Complex.abs_re_le_norm (z - 1)).trans h
  have h2 := abs_le.1 h1
  simp only [Complex.sub_re, Complex.one_re] at h2
  linarith [h2.1]

private lemma outerEndpoint_ne_zero {z : ℂ} (h : z ∈ Complex.slitPlane) : z ≠ 0 := by
  intro h0
  rw [Complex.mem_slitPlane_iff, h0] at h
  simp at h

/-- The endpoint unit and the outer formal arguments are analytic in the small and bounded arguments on
the polydisc of radius `8 r` and the bounded room, the unit stays within `1/8` of `1`, and the formal
arguments stay in the common formal room.
Proof sketch: with `d = additiveASlowDenominator S`, `r = additiveAChargeRadius d`, `y = additiveAComplexBoundedCLM C w`,
`w ∈ room`: `‖y.1‖, ‖y.2.1‖ < 7/4 c' m`, `c' ≤ additiveAChargeCoreFraction ≤ (1/2000) / (8 r)^{d (1 + E)}`, so for
`‖ζ‖ < 8 r`: `‖y.1 ζ₀^d‖, ‖y.1 ζ₀^{d-1} ζ₁‖ ≤ ‖y.1‖ (8 r)^d < 1/4096`; then `(1, a, 1 - b) ∈ inverseActionRoom` and
`‖inverseAction (1, a, 1 - b) - (1 - b)‖ ≤ 16 ‖a‖ ‖1 - b‖` (`inverseAction_spec`), so `‖U' - 1‖ < 1/8`; analyticity by
composition (`inverseAction_spec`, `AnalyticAt.cpow` at `U'` in the slit plane, polynomials). Room: positive profiles
`‖χ‖ (9/8)^E`, negative `‖χ‖ (8r)^{d|e|} (9/8)^E`, correction `‖δ‖ (8r)^d (8/7)`, all below
`m (8r)^{-d(1+E)} (9/8)^E 2^{-11} < A.formal.profileRadius` (`m ≤ P.profileRadius < A.formal.profileRadius / 8`);
parameters within `7/4 c' P.parameterRadius < 4 A.formal.parameterRadius`.
Source: `06-additive.tex:1079–1089`. -/
theorem outerArguments_analytic {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {κ : ℝ}
    {a : ℕ} {K : ScalarKernel a} (C : AdditiveACertificate K S) :
    let d := additiveASlowDenominator S
    let r := additiveAChargeRadius d
    let room := additiveAChargeRoom C κ
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius))
    AnalyticOnNhd ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
        outerUnit S p.1 (additiveAComplexBoundedCLM C p.2)) (Metric.ball 0 (8 * r) ×ˢ room) ∧
      AnalyticOnNhd ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
        outerArguments S p.1 (additiveAComplexBoundedCLM C p.2)) (Metric.ball 0 (8 * r) ×ˢ room) ∧
      ∀ ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (8 * r), ∀ w ∈ room,
        ‖outerUnit S ζ (additiveAComplexBoundedCLM C w) - 1‖ < 1 / 8 ∧
          outerArguments S ζ (additiveAComplexBoundedCLM C w) ∈
            formalSlowRoom S (A.formal.profileRadius / 4) (A.formal.parameterRadius / 4) := by
  intro d r room
  have hd1 : 1 ≤ d := additiveASlowDenominator_pos S
  have hr_eq : r = 16 * (d : ℝ) + 32 := rfl
  have hR : (2 : ℝ) ≤ 8 * r := by
    rw [hr_eq]
    have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  have hR0 : 0 < 8 * r := by linarith
  set E : ℕ := additiveARoomExponentBound (additiveARoomData S) with hE_def
  set m : ℝ := min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt with hm_def
  have hm8 : m ≤ 1 / 8 := (min_le_right _ _).trans L.geometry.tilt_small.le
  have hmP : m ≤ P.profileRadius := (min_le_left _ _).trans (min_le_left _ _)
  have hPR : 8 * P.profileRadius < A.formal.profileRadius := P.profile_inside
  have hPpos : 0 < P.profileRadius := P.profileRadius_positive
  have hPRpos : 0 < A.formal.profileRadius := by linarith
  have hParP : 8 * P.parameterRadius < A.formal.parameterRadius := P.parameter_inside
  have hParP0 : 0 < P.parameterRadius := P.parameterRadius_positive
  have hcore : c' * (8 * r) ^ (d * (1 + E)) ≤ 1 / 2000 := by
    have hfrac : additiveAChargeFraction (additiveARoomData S) ≤ 1 / 2000 := by
      unfold additiveAChargeFraction passageFraction
      exact min_le_left _ _
    have hpos : 0 < (8 * r) ^ (d * (1 + E)) := pow_pos hR0 _
    unfold additiveAChargeCoreFraction at hcc
    exact ((le_div_iff₀ hpos).1 hcc).trans hfrac
  have hc1 : c' ≤ 1 / 2000 := by
    have h1 : (1 : ℝ) ≤ (8 * r) ^ (d * (1 + E)) := one_le_pow₀ (by linarith)
    have h2 : c' ≤ c' * (8 * r) ^ (d * (1 + E)) := le_mul_of_one_le_right hc'.le h1
    linarith
  have hKd : c' * (8 * r) ^ d ≤ 1 / 2000 := by
    have h1 : (1 : ℝ) ≤ (8 * r) ^ (d * E) := one_le_pow₀ (by linarith)
    have h2 : (8 * r) ^ (d * (1 + E)) = (8 * r) ^ d * (8 * r) ^ (d * E) := by
      rw [show d * (1 + E) = d + d * E by ring, pow_add]
    have h3 : c' * (8 * r) ^ d ≤ c' * (8 * r) ^ d * (8 * r) ^ (d * E) :=
      le_mul_of_one_le_right (mul_pos hc' (pow_pos hR0 d)).le h1
    have h4 : c' * (8 * r) ^ d * (8 * r) ^ (d * E) = c' * (8 * r) ^ (d * (1 + E)) := by
      rw [h2]; ring
    linarith
  have hEle : ∀ j : Fin S.slow.count, ⌈|((S.slow.exponent j : ℚ) : ℝ)|⌉₊ ≤ E := fun j =>
    Finset.single_le_sum (f := fun j : Fin S.slow.count => ⌈|((S.slow.exponent j : ℚ) : ℝ)|⌉₊)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hEQR : ∀ j : Fin S.slow.count, |((S.slow.exponent j : ℚ) : ℝ)| ≤ (E : ℝ) := fun j =>
    (Nat.le_ceil _).trans (by exact_mod_cast hEle j)
  have hEQ : ∀ j : Fin S.slow.count, -(S.slow.exponent j) ≤ (E : ℚ) := fun j => by
    have h1 := hEQR j
    have h2 : -((S.slow.exponent j : ℚ) : ℝ) ≤ (E : ℝ) := by
      linarith [neg_abs_le ((S.slow.exponent j : ℚ) : ℝ)]
    exact_mod_cast h2
  have hbox : ∀ w ∈ room, ‖(additiveAComplexBoundedCLM C w).1‖ < 7 / 4 * (c' * m) ∧
      ‖(additiveAComplexBoundedCLM C w).2.1‖ < 7 / 4 * (c' * m) ∧
      ‖(additiveAComplexBoundedCLM C w).2.2.2 - complexify S.parameterCenter‖ <
        7 / 4 * (c' * P.parameterRadius) := by
    intro w hw
    simp only [room, additiveAChargeRoom, additiveABoundedBox, Set.mem_ofPred_eq] at hw
    obtain ⟨⟨h1, h2, -, h4⟩, -⟩ := hw
    exact ⟨h1, h2, h4⟩
  have key : ∀ (ζ : Fin 5 → ℂ) (y : AdditiveABoundedPoint S),
      ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (8 * r) → ‖y.1‖ < 7 / 4 * (c' * m) →
      ((1 : ℂ), y.1 * ζ 0 ^ d, 1 - y.1 * ζ 0 ^ (d - 1) * ζ 1) ∈ inverseActionRoom ∧
      ‖outerUnit S ζ y - 1‖ ≤ 18 * (‖y.1‖ * (8 * r) ^ d) ∧
      ‖y.1‖ * (8 * r) ^ d < 7 / 64000 ∧ ‖y.1‖ * (8 * r) ^ d * E ≤ 7 / 64000 := by
    intro ζ y hζ hy1
    have hζn : ‖ζ‖ < 8 * r := by simpa only [mem_ball_zero_iff] using hζ
    have hζ0 : ‖ζ 0‖ ≤ 8 * r := (norm_le_pi_norm ζ 0).trans hζn.le
    have hζ1 : ‖ζ 1‖ ≤ 8 * r := (norm_le_pi_norm ζ 1).trans hζn.le
    obtain ⟨hu1, hu2⟩ := outerEndpoint_small c' m (8 * r) d E hc' hm8 hR hd1 hcore hy1
    have hu0 : 0 ≤ ‖y.1‖ * (8 * r) ^ d := mul_nonneg (norm_nonneg _) (pow_nonneg hR0.le d)
    have hua : ‖y.1 * ζ 0 ^ d‖ ≤ ‖y.1‖ * (8 * r) ^ d := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hζ0 d) (norm_nonneg _)
    have hpowd : (8 * r) ^ d = (8 * r) ^ (d - 1) * (8 * r) := by
      rw [← pow_succ]
      congr 1
      omega
    have hub : ‖y.1 * ζ 0 ^ (d - 1) * ζ 1‖ ≤ ‖y.1‖ * (8 * r) ^ d := by
      rw [norm_mul, norm_mul, norm_pow, hpowd]
      calc ‖y.1‖ * ‖ζ 0‖ ^ (d - 1) * ‖ζ 1‖
          ≤ ‖y.1‖ * (8 * r) ^ (d - 1) * (8 * r) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hζ0 _)
                (norm_nonneg _)
            · exact hζ1
            · exact norm_nonneg _
            · exact mul_nonneg (norm_nonneg _) (pow_nonneg hR0.le _)
        _ = ‖y.1‖ * ((8 * r) ^ (d - 1) * (8 * r)) := by ring
    have hmem : ((1 : ℂ), y.1 * ζ 0 ^ d, 1 - y.1 * ζ 0 ^ (d - 1) * ζ 1) ∈ inverseActionRoom :=
      outerEndpoint_mem_room (by linarith) (by linarith)
    refine ⟨hmem, ?_, hu1, hu2⟩
    exact outerEndpoint_unit_bound hua hub hu0 (by linarith) hmem
  have hformal : ∀ (ζ : Fin 5 → ℂ) (y : AdditiveABoundedPoint S),
      ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (8 * r) → ‖y.1‖ < 7 / 4 * (c' * m) →
      ‖y.2.1‖ < 7 / 4 * (c' * m) →
      ‖y.2.2.2 - complexify S.parameterCenter‖ < 7 / 4 * (c' * P.parameterRadius) →
      outerArguments S ζ y ∈
        formalSlowRoom S (A.formal.profileRadius / 4) (A.formal.parameterRadius / 4) := by
    intro ζ y hζ h1 h2 h3
    obtain ⟨-, hU, hu1, hu2⟩ := key ζ y hζ h1
    obtain ⟨hlow, hup⟩ := outerEndpoint_norm_bounds hU
    have hζn : ‖ζ‖ < 8 * r := by simpa only [mem_ball_zero_iff] using hζ
    have hζ0 : ‖ζ 0‖ ≤ 8 * r := (norm_le_pi_norm ζ 0).trans hζn.le
    have hu0 : 0 ≤ ‖y.1‖ * (8 * r) ^ d := mul_nonneg (norm_nonneg _) (pow_nonneg hR0.le d)
    have hx : 18 * (‖y.1‖ * (8 * r) ^ d) ≤ 1 / 2 := by linarith
    have hE1 : 2 * (18 * (‖y.1‖ * (8 * r) ^ d)) * (E : ℝ) ≤ 1 / 2 := by linarith
    have hexp : ∀ j : Fin S.slow.count,
        ‖outerUnit S ζ y ^ ((S.slow.exponent j : ℚ) : ℂ)‖ ≤ 3 := by
      intro j
      have h := outerEndpoint_norm_cpow_le (z := outerUnit S ζ y)
        (x := 18 * (‖y.1‖ * (8 * r) ^ d)) (E := (E : ℝ))
        (e := ((S.slow.exponent j : ℚ) : ℝ)) (by linarith) hx hlow hup (hEQR j)
      rw [Complex.ofReal_ratCast] at h
      have hexp1 : Real.exp (2 * (18 * (‖y.1‖ * (8 * r) ^ d)) * (E : ℝ)) ≤ 2 :=
        outerEndpoint_exp_le_two hE1
      exact h.trans (hexp1.trans (by norm_num))
    have hN : ∀ j : Fin S.slow.count, outerNegativePower S j ≤ d * (1 + E) := fun j =>
      (outerEndpoint_neg_power_le (S.slow.exponent j) d E (additiveASlowDenominator_dvd S j)
        (hEQ j)).trans (Nat.mul_le_mul le_rfl (Nat.le_add_left E 1))
    have hfirst : ‖(fun i : Fin (S.slow.count + 1) =>
        outerArguments S ζ y (Fin.castAdd S.ordinaryDimension i))‖ <
        4 * (A.formal.profileRadius / 4) := by
      have hPR4 : 4 * (A.formal.profileRadius / 4) = A.formal.profileRadius := by ring
      rw [hPR4, pi_norm_lt_iff hPRpos]
      intro i
      induction i using Fin.addCases with
      | left j =>
        simp only [outerArguments, Fin.append_left]
        have hχ : ‖y.2.1 j‖ < 7 / 32 * c' * A.formal.profileRadius := by
          have h4 : ‖y.2.1 j‖ ≤ ‖y.2.1‖ := norm_le_pi_norm _ j
          have h5 : c' * m ≤ c' * P.profileRadius := mul_le_mul_of_nonneg_left hmP hc'.le
          nlinarith
        by_cases hq : S.slow.exponent j < 0
        · simp only [hq, ↓reduceIte]
          have hG : ‖ζ 0 ^ outerNegativePower S j‖ ≤ (8 * r) ^ (d * (1 + E)) := by
            rw [norm_pow]
            exact (pow_le_pow_left₀ (norm_nonneg _) hζ0 _).trans
              (pow_le_pow_right₀ (by linarith) (hN j))
          have hmul1 : ‖y.2.1 j‖ * ‖outerUnit S ζ y ^ ((S.slow.exponent j : ℚ) : ℂ)‖ ≤
              ‖y.2.1 j‖ * 3 := mul_le_mul_of_nonneg_left (hexp j) (norm_nonneg _)
          have hmul2 : ‖y.2.1 j‖ * ‖outerUnit S ζ y ^ ((S.slow.exponent j : ℚ) : ℂ)‖ *
              ‖ζ 0 ^ outerNegativePower S j‖ ≤ ‖y.2.1 j‖ * 3 * (8 * r) ^ (d * (1 + E)) :=
            mul_le_mul hmul1 hG (norm_nonneg _) (by positivity)
          have hlt : ‖y.2.1 j‖ * 3 * (8 * r) ^ (d * (1 + E)) <
              7 / 32 * c' * A.formal.profileRadius * 3 * (8 * r) ^ (d * (1 + E)) := by
            have := mul_lt_mul_of_pos_right hχ
              (mul_pos (by norm_num : (0 : ℝ) < 3) (pow_pos hR0 (d * (1 + E))))
            linarith
          have hfin : A.formal.profileRadius * (c' * (8 * r) ^ (d * (1 + E))) ≤
              A.formal.profileRadius * (1 / 2000) :=
            mul_le_mul_of_nonneg_left hcore hPRpos.le
          rw [norm_mul, norm_mul]
          linarith
        · simp only [hq, ↓reduceIte, mul_one]
          have hmul1 : ‖y.2.1 j‖ * ‖outerUnit S ζ y ^ ((S.slow.exponent j : ℚ) : ℂ)‖ ≤
              ‖y.2.1 j‖ * 3 := mul_le_mul_of_nonneg_left (hexp j) (norm_nonneg _)
          have hc1PR : c' * A.formal.profileRadius ≤ 1 / 2000 * A.formal.profileRadius :=
            mul_le_mul_of_nonneg_right hc1 hPRpos.le
          rw [norm_mul]
          linarith
      | right z =>
        simp only [outerArguments, Fin.append_left, Fin.append_right]
        have hUhalf : 1 / 2 ≤ ‖outerUnit S ζ y‖ := by linarith
        have hZ : ‖ζ 0 ^ d‖ ≤ (8 * r) ^ d := by
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) hζ0 d
        have hX : ‖y.1‖ * ‖ζ 0 ^ d‖ ≤ ‖y.1‖ * (8 * r) ^ d :=
          mul_le_mul_of_nonneg_left hZ (norm_nonneg _)
        have hYR : ‖y.1‖ * (8 * r) ^ d < 7 / 4 * P.profileRadius / 2000 := by
          have h6 : ‖y.1‖ * (8 * r) ^ d < 7 / 4 * (c' * m) * (8 * r) ^ d :=
            mul_lt_mul_of_pos_right h1 (pow_pos hR0 d)
          have h7 : m * (c' * (8 * r) ^ d) ≤ P.profileRadius * (1 / 2000) :=
            mul_le_mul hmP hKd (mul_pos hc' (pow_pos hR0 d)).le hPpos.le
          linarith
        have hPU : A.formal.profileRadius * (1 / 2) ≤
            A.formal.profileRadius * ‖outerUnit S ζ y‖ :=
          mul_le_mul_of_nonneg_left hUhalf hPRpos.le
        rw [norm_div, norm_mul, div_lt_iff₀ (show (0 : ℝ) < ‖outerUnit S ζ y‖ by linarith)]
        linarith
    have hpar : ‖(fun i : Fin S.ordinaryDimension =>
        outerArguments S ζ y (Fin.natAdd (S.slow.count + 1) i)) - complexify S.parameterCenter‖ <
        4 * (A.formal.parameterRadius / 4) := by
      have hfun : (fun i : Fin S.ordinaryDimension =>
          outerArguments S ζ y (Fin.natAdd (S.slow.count + 1) i)) = y.2.2.2 := by
        funext i
        simp only [outerArguments, Fin.append_right]
      have hc1P : c' * P.parameterRadius ≤ 1 / 2000 * P.parameterRadius :=
        mul_le_mul_of_nonneg_right hc1 hParP0.le
      have hPar4 : 4 * (A.formal.parameterRadius / 4) = A.formal.parameterRadius := by ring
      rw [hfun, hPar4]
      linarith
    simp only [formalSlowRoom, Set.mem_ofPred_eq]
    exact ⟨hfirst, hpar⟩
  have hunit_an : ∀ p0 ∈ Metric.ball (0 : Fin 5 → ℂ) (8 * r) ×ˢ room,
      AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
        outerUnit S p.1 (additiveAComplexBoundedCLM C p.2)) p0 := by
    intro p0 hp0
    obtain ⟨hζ, hw⟩ := hp0
    obtain ⟨hmem, -, -, -⟩ :=
      key p0.1 (additiveAComplexBoundedCLM C p0.2) hζ (hbox p0.2 hw).1
    have hY : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
        additiveAComplexBoundedCLM C p.2) p0 :=
      ((additiveAComplexBoundedCLM C).analyticAt _).comp analyticAt_snd
    have hY1 : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
        (additiveAComplexBoundedCLM C p.2).1) p0 :=
      analyticAt_fst.comp hY
    have hZ0 : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a => p.1 0) p0 :=
      (outerEndpoint_analyticAt_coord (0 : Fin 5)).comp analyticAt_fst
    have hZ1 : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a => p.1 1) p0 :=
      (outerEndpoint_analyticAt_coord (1 : Fin 5)).comp analyticAt_fst
    have hΦ : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
        ((1 : ℂ), (additiveAComplexBoundedCLM C p.2).1 * p.1 0 ^ d,
          1 - (additiveAComplexBoundedCLM C p.2).1 * p.1 0 ^ (d - 1) * p.1 1)) p0 :=
      analyticAt_const.prod ((hY1.mul (hZ0.pow d)).prod
        (analyticAt_const.sub ((hY1.mul (hZ0.pow (d - 1))).mul hZ1)))
    exact AnalyticAt.comp (g := inverseAction)
      (f := fun p : (Fin 5 → ℂ) × ComplexSpace a =>
        ((1 : ℂ), (additiveAComplexBoundedCLM C p.2).1 * p.1 0 ^ d,
          1 - (additiveAComplexBoundedCLM C p.2).1 * p.1 0 ^ (d - 1) * p.1 1))
      (x := p0) (inverseAction_spec.1 _ hmem) hΦ
  have hargs_an : ∀ p0 ∈ Metric.ball (0 : Fin 5 → ℂ) (8 * r) ×ˢ room,
      AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
        outerArguments S p.1 (additiveAComplexBoundedCLM C p.2)) p0 := by
    intro p0 hp0
    have hunit := hunit_an p0 hp0
    obtain ⟨hζ, hw⟩ := hp0
    obtain ⟨-, hU, hu1, -⟩ :=
      key p0.1 (additiveAComplexBoundedCLM C p0.2) hζ (hbox p0.2 hw).1
    have hslit : outerUnit S p0.1 (additiveAComplexBoundedCLM C p0.2) ∈ Complex.slitPlane :=
      outerEndpoint_mem_slit hU (by linarith)
    have hne := outerEndpoint_ne_zero hslit
    have hY : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
        additiveAComplexBoundedCLM C p.2) p0 :=
      ((additiveAComplexBoundedCLM C).analyticAt _).comp analyticAt_snd
    have hY1 : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
        (additiveAComplexBoundedCLM C p.2).1) p0 :=
      analyticAt_fst.comp hY
    have hZ0 : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a => p.1 0) p0 :=
      (outerEndpoint_analyticAt_coord (0 : Fin 5)).comp analyticAt_fst
    have hYj : ∀ j : Fin S.slow.count, AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
        (additiveAComplexBoundedCLM C p.2).2.1 j) p0 := fun j =>
      (outerEndpoint_analyticAt_coord j).comp (analyticAt_fst.comp (analyticAt_snd.comp hY))
    have hYl : ∀ l : Fin S.ordinaryDimension,
        AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
          (additiveAComplexBoundedCLM C p.2).2.2.2 l) p0 := fun l =>
      (outerEndpoint_analyticAt_coord l).comp
        (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp hY)))
    refine analyticAt_pi_iff.2 ?_
    intro i
    induction i using Fin.addCases with
    | left k =>
      induction k using Fin.addCases with
      | left j =>
        simp only [outerArguments, Fin.append_left]
        by_cases hq : S.slow.exponent j < 0
        · simp only [hq, ↓reduceIte]
          exact ((hYj j).mul (hunit.cpow analyticAt_const hslit)).mul (hZ0.pow _)
        · simp only [hq, ↓reduceIte]
          exact ((hYj j).mul (hunit.cpow analyticAt_const hslit)).mul analyticAt_const
      | right z =>
        simp only [outerArguments, Fin.append_left, Fin.append_right]
        exact (hY1.mul (hZ0.pow d)).div hunit hne
    | right l =>
      simp only [outerArguments, Fin.append_right]
      exact hYl l
  refine ⟨hunit_an, hargs_an, ?_⟩
  intro ζ hζ w hw
  have hb := hbox w hw
  obtain ⟨-, hU, hu1, -⟩ := key ζ (additiveAComplexBoundedCLM C w) hζ hb.1
  exact ⟨lt_of_le_of_lt hU (by linarith), hformal ζ _ hζ hb.1 hb.2.1 hb.2.2⟩

end Hilbert16.AdditiveA
