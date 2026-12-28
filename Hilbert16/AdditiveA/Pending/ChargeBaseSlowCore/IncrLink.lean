import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ChargeSeries
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.AdditiveA.PassageExistence
import Hilbert16.AdditiveA.PassageRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.FormalRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.GraphAnchorWide
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrCongr
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrPath
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerAnchorLateral
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerPointMem
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.PrincipalArgs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Split
import Hilbert16.AdditiveA.Pending.NeighborBox
import Hilbert16.AdditiveA.Pending.ParametersBox
import Hilbert16.AdditiveA.Pending.PolygonStar
import Hilbert16.AdditiveA.Pending.ProfilesAgree
import Hilbert16.AdditiveA.Pending.SlopeLipschitz
import Hilbert16.AdditiveA.Pending.TransformCurve
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAEquation
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALinearSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAStateSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Entry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowPartial
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAWorkingPoint
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.LateralFormalArguments
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # The slow increment at the inner point and the actual increment -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The numerator of `e D` for a rational `e ≥ 0` whose denominator divides `D` is the natural number `e D`. -/
private lemma incrLink_natCast_mul (e : ℚ) (D : ℕ) (hD : e.den ∣ D) (he : 0 ≤ e) :
    (((e * (D : ℚ)).num.toNat : ℕ) : ℂ) = (e : ℂ) * (D : ℂ) := by
  obtain ⟨m, rfl⟩ := hD
  have h1 : e * ((e.den * m : ℕ) : ℚ) = ((e.num * (m : ℤ) : ℤ) : ℚ) := by
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  have hnum : 0 ≤ e.num * (m : ℤ) := mul_nonneg (Rat.num_nonneg.mpr he) (by positivity)
  have h2 : (((e * ((e.den * m : ℕ) : ℚ)).num.toNat : ℕ) : ℂ) = ((e.num * (m : ℤ) : ℤ) : ℂ) := by
    rw [h1, Rat.num_intCast]
    exact_mod_cast Int.toNat_of_nonneg hnum
  have h3 := congrArg (fun q : ℚ => (q : ℂ)) h1
  push_cast at h3
  rw [h2]
  push_cast
  linear_combination -h3

/-- The charge arguments through the principal logarithms. -/
private lemma incrLink_chargeArguments {q Q : ℂ} (d : ℕ) (hq : q ≠ 0) (hQ : Q ≠ 0) :
    chargeArguments d q Q 0 = Complex.exp (Complex.log q / d - Complex.log Q / d) := by
  show chargePower d 1 q * chargePower d (-1) Q = _
  unfold chargePower
  rw [Complex.cpow_def_of_ne_zero hq, Complex.cpow_def_of_ne_zero hQ, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The `d`-th power of the charge argument `z` is the ratio `q / Q`. -/
private lemma incrLink_chargeArguments_pow {q Q : ℂ} {d : ℕ} (hd : (d : ℂ) ≠ 0) (hq : q ≠ 0) (hQ : Q ≠ 0) :
    chargeArguments d q Q 0 ^ d = q / Q := by
  rw [incrLink_chargeArguments d hq hQ, ← Complex.exp_nat_mul]
  have h : (d : ℂ) * (Complex.log q / d - Complex.log Q / d) = Complex.log q - Complex.log Q := by
    field_simp
  rw [h, Complex.exp_sub, Complex.exp_log hq, Complex.exp_log hQ]

/-- The amplitude identity `z^n exp(-e log q) = exp(-e log Q)` for `n = e d`, with `z` the charge argument. -/
private lemma incrLink_amp {q Q : ℂ} {d : ℕ} (hd : (d : ℂ) ≠ 0) (hq : q ≠ 0) (hQ : Q ≠ 0) (e : ℚ) (n : ℕ)
    (hn : (n : ℂ) = (e : ℂ) * (d : ℂ)) :
    chargeArguments d q Q 0 ^ n * Complex.exp (-(e : ℂ) * Complex.log q) =
      Complex.exp (-(e : ℂ) * Complex.log Q) := by
  rw [incrLink_chargeArguments d hq hQ, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  rw [hn]
  field_simp
  ring

/-- The exponent `innerPositivePower` of a nonnegative slow exponent, as a complex number. -/
private lemma incrLink_pos_cast (S : AdditiveASpec) (j : Fin S.slow.count) (he : 0 ≤ S.slow.exponent j) :
    ((innerPositivePower S j : ℕ) : ℂ) = (S.slow.exponent j : ℂ) * ((additiveASlowDenominator S : ℕ) : ℂ) := by
  unfold innerPositivePower
  exact incrLink_natCast_mul _ _ (additiveASlowDenominator_dvd S j) he

/-- Splitting `log q = log 2 + log (q/2)` inside an exponential with a rational exponent. -/
private lemma incrLink_exp_split {q : ℂ} (hq : q ≠ 0) (e : ℚ) :
    Complex.exp (-(e : ℂ) * Complex.log q) =
      Complex.exp (-(e : ℂ) * Complex.log 2) * Complex.exp (-(e : ℂ) * Complex.log (q / 2)) := by
  rw [← Complex.exp_add]
  congr 1
  have hq2 : q / 2 ≠ 0 := div_ne_zero hq two_ne_zero
  have h2 : Complex.log q = Complex.log 2 + Complex.log (q / 2) := by
    have h := Complex.log_ofReal_mul (r := 2) (by norm_num) hq2
    have e2 : ((2:ℝ):ℂ) * (q / 2) = q := by push_cast; ring
    rw [e2] at h
    have hl : ((Real.log 2 : ℝ) : ℂ) = Complex.log 2 := by
      have := Complex.ofReal_log (x := 2) (by norm_num)
      simpa using this
    rw [h, hl]
  rw [h2]
  ring

private lemma incrLink_weight_castSucc (T : SlowProfileList) (j : Fin T.count) :
    additiveSlowWeight T (Fin.castSucc j) = T.exponent j := by
  rw [additiveSlowWeight]
  exact Fin.append_left _ _ j

private lemma incrLink_weight_last (T : SlowProfileList) :
    additiveSlowWeight T (Fin.last T.count) = -1 := by
  rw [additiveSlowWeight]
  exact Fin.append_right _ _ 0

private lemma incrLink_pp_castSucc {S : AdditiveASpec} (Q δ : ℂ) (χ : ComplexSpace S.slow.count)
    (η : ComplexSpace S.ordinaryDimension) (j : Fin S.slow.count) :
    passageParameters S Q δ χ η (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) =
      χ j * (if S.slow.exponent j < 0 then 1 else Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log Q)) := by
  rw [passageParameters, Fin.append_left]
  exact Fin.append_left _ _ j

private lemma incrLink_pp_last {S : AdditiveASpec} (Q δ : ℂ) (χ : ComplexSpace S.slow.count)
    (η : ComplexSpace S.ordinaryDimension) :
    passageParameters S Q δ χ η (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = δ := by
  rw [passageParameters, Fin.append_left]
  exact Fin.append_right _ _ 0

private lemma incrLink_ia_castSucc {S : AdditiveASpec} (q z : ℂ) (y : AdditiveABoundedPoint S)
    (j : Fin S.slow.count) :
    innerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) =
      y.2.1 j * (if S.slow.exponent j < 0 then Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log 2)
        else z ^ innerPositivePower S j * Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q)) := by
  rw [innerAmplitudes, Fin.append_left]
  exact Fin.append_left _ _ j

private lemma incrLink_ia_last {S : AdditiveASpec} (q z : ℂ) (y : AdditiveABoundedPoint S) :
    innerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = 2 * y.1 := by
  rw [innerAmplitudes, Fin.append_left]
  exact Fin.append_right _ _ 0

/-- The normalized slow increment at the inner point uses the same amplitudes as the actual passage at the frozen moduli:
`innerUnitAmplitudes` at `z = (q/Q)^{1/d}` is `passageParameters` (`06-additive.tex:1065–1078`). -/
private lemma incrLink_unitAmplitudes {S : AdditiveASpec} {q Q : ℂ} (hq : q ≠ 0) (hQ : Q ≠ 0)
    (y : AdditiveABoundedPoint S) :
    innerUnitAmplitudes S q (chargeArguments (additiveASlowDenominator S) q Q 0) y =
      passageParameters S Q y.1 y.2.1 y.2.2.2 := by
  have hd : ((additiveASlowDenominator S : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (additiveASlowDenominator_pos S).ne'
  funext i
  unfold innerUnitAmplitudes passageParameters
  refine Fin.addCases (fun k => ?_) (fun l => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun l => ?_) k
    · simp only [Fin.append_left]
      split_ifs with h
      · rfl
      · congr 1
        exact incrLink_amp hd hq hQ _ _ (incrLink_pos_cast S j (not_lt.mp h))
    · simp only [Fin.append_left, Fin.append_right]
  · simp only [Fin.append_right]

/-- The positive-weight hypothesis of `slowIncrement_congr` for the passage parameters and the inner amplitudes. -/
private lemma incrLink_congr_pos {S : AdditiveASpec} {q Q : ℂ} (hq : q ≠ 0) (hQ : Q ≠ 0)
    (y : AdditiveABoundedPoint S) :
    ∀ i : Fin (S.slow.count + 1), 0 < additiveSlowWeight S.slow i →
      passageParameters S Q y.1 y.2.1 y.2.2.2 (Fin.castAdd S.ordinaryDimension i) =
        innerAmplitudes S q (chargeArguments (additiveASlowDenominator S) q Q 0) y
          (Fin.castAdd S.ordinaryDimension i) := by
  have hd : ((additiveASlowDenominator S : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (additiveASlowDenominator_pos S).ne'
  intro i hi
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · rw [incrLink_weight_castSucc] at hi
    have hn : ¬ S.slow.exponent j < 0 := not_lt.mpr hi.le
    rw [incrLink_pp_castSucc, incrLink_ia_castSucc, if_neg hn, if_neg hn]
    rw [incrLink_amp hd hq hQ _ _ (incrLink_pos_cast S j hi.le)]
  · rw [incrLink_weight_last] at hi
    norm_num at hi

/-- The non-positive-weight hypothesis of `slowIncrement_congr`: the clock change from `q` to `q/2` is compensated by
the factor `2^{-e}` on negative slots, the factor `(q/2)` on the correction slot. -/
private lemma incrLink_congr_neg {S : AdditiveASpec} {q Q : ℂ} (hq : q ≠ 0)
    (y : AdditiveABoundedPoint S) :
    ∀ i : Fin (S.slow.count + 1), ¬ 0 < additiveSlowWeight S.slow i →
      passageParameters S Q y.1 y.2.1 y.2.2.2 (Fin.castAdd S.ordinaryDimension i) *
          Complex.exp (-(additiveSlowWeight S.slow i : ℂ) * Complex.log q) =
        innerAmplitudes S q (chargeArguments (additiveASlowDenominator S) q Q 0) y
            (Fin.castAdd S.ordinaryDimension i) *
          Complex.exp (-(additiveSlowWeight S.slow i : ℂ) * Complex.log (q / 2)) := by
  intro i hi
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · rw [incrLink_weight_castSucc] at hi ⊢
    have he : S.slow.exponent j ≤ 0 := not_lt.mp hi
    rw [incrLink_pp_castSucc, incrLink_ia_castSucc]
    rcases lt_or_ge (S.slow.exponent j) 0 with hlt | hge
    · rw [if_pos hlt, if_pos hlt, incrLink_exp_split hq]
      ring
    · have hez : S.slow.exponent j = 0 := le_antisymm he hge
      simp [hez, innerPositivePower]
  · rw [incrLink_weight_last, incrLink_pp_last, incrLink_ia_last]
    have h1 : Complex.exp (-((((-1 : ℚ)) : ℚ) : ℂ) * Complex.log q) = q := by
      rw [show -((((-1 : ℚ)) : ℚ) : ℂ) * Complex.log q = Complex.log q by push_cast; ring]
      exact Complex.exp_log hq
    have h2 : Complex.exp (-((((-1 : ℚ)) : ℚ) : ℂ) * Complex.log (q / 2)) = q / 2 := by
      rw [show -((((-1 : ℚ)) : ℚ) : ℂ) * Complex.log (q / 2) = Complex.log (q / 2) by push_cast; ring]
      exact Complex.exp_log (div_ne_zero hq two_ne_zero)
    rw [h1, h2]
    ring

/-- The normalization at the anchor agrees for the passage parameters and for the inner unit amplitudes. -/
private lemma incrLink_norm_eq {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
    {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A) (ε R : ℝ) {q Q : ℂ}
    (hq : q ≠ 0) (hQ : Q ≠ 0) (y : AdditiveABoundedPoint S) :
    slowChargeNormalization P ε R q
        (innerUnitAmplitudes S q (chargeArguments (additiveASlowDenominator S) q Q 0) y) =
      slowChargeNormalization P ε R q (passageParameters S Q y.1 y.2.1 y.2.2.2) := by
  rw [incrLink_unitAmplitudes hq hQ y]

private lemma incrLink_farReal_padding_le (G : AdditiveLateralGeometry) (upper : Bool) {q₀ R₀ : ℝ}
    (hq : G.threshold < q₀) (h4 : 4 * q₀ < R₀) : G.padding ≤ G.tilt := by
  by_contra hcon
  have hcon : G.tilt < G.padding := lt_of_not_ge hcon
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

private lemma incrLink_farReal_ball_subset (G : AdditiveLateralGeometry) (upper : Bool) {q₀ R₀ ρ : ℝ}
    (hq₀ : G.threshold < q₀) (hR₀ : 4 * q₀ < R₀)
    (hqρ : 4 * q₀ < ρ) (hρ₂ : ρ ≤ 4 * R₀) :
    Metric.ball (ρ : ℂ) (G.padding / 2 * ‖(ρ : ℂ)‖) ⊆
      additivePolygon G.factor G.slope G.obstacle G.tilt q₀ R₀ upper := by
  intro ζ hζ
  have hpad := incrLink_farReal_padding_le G upper hq₀ hR₀
  have hq0 : 0 < q₀ := by linarith [G.threshold_large]
  have hR0 : 0 < R₀ := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hqρ' : q₀ < ρ := by linarith
  have hnorm_ρ : ‖(ρ : ℂ)‖ = ρ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hρ0.le]
  rw [Metric.mem_ball, dist_eq_norm, hnorm_ρ] at hζ
  have hrad : G.padding / 2 * ρ ≤ ρ / 16 := by
    have h1 : G.padding / 2 ≤ (1 : ℝ) / 16 := by
      linarith [hpad, G.tilt_small]
    have h2 := mul_le_mul_of_nonneg_right h1 hρ0.le
    linarith
  have hζ_dist : ‖ζ - (ρ : ℂ)‖ < ρ / 16 := lt_of_lt_of_le hζ hrad
  have hre_diff : |ζ.re - ρ| ≤ ‖ζ - (ρ : ℂ)‖ := by
    have h := Complex.abs_re_le_norm (ζ - (ρ : ℂ))
    rwa [Complex.sub_re, Complex.ofReal_re] at h
  have him_diff : |ζ.im| ≤ ‖ζ - (ρ : ℂ)‖ := by
    have h := Complex.abs_im_le_norm (ζ - (ρ : ℂ))
    rwa [Complex.sub_im, Complex.ofReal_im, sub_zero] at h
  have hre_bound : |ζ.re - ρ| < ρ / 16 := lt_of_le_of_lt hre_diff hζ_dist
  have him_bound : |ζ.im| < G.padding / 2 * ρ := lt_of_le_of_lt him_diff hζ
  rw [abs_lt] at hre_bound
  have hre_pos : 15 / 16 * ρ < ζ.re := by linarith
  have hre_up : ζ.re < 17 / 16 * ρ := by linarith
  have hre_pos0 : 0 < ζ.re := by linarith
  have habs_re : |ζ.re| = ζ.re := abs_of_pos hre_pos0
  have habs_re_up : |ζ.re| < 17 / 16 * ρ := by rw [habs_re]; exact hre_up
  have hfac : 17 / 16 * (4 * R₀) < G.factor * R₀ := by
    have h8 : 8 < G.factor := G.factor_large
    nlinarith
  have hfac_re : |ζ.re| < G.factor * R₀ := by
    have h1 : 17 / 16 * ρ ≤ 17 / 16 * (4 * R₀) :=
      mul_le_mul_of_nonneg_left hρ₂ (by norm_num)
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : 0 < G.factor * R₀ := mul_pos (by linarith [G.factor_large]) hR0
    linarith
  · rw [← habs_re]
    exact hfac_re
  · have h_im_le : |ζ.im| < ρ / 16 := lt_of_le_of_lt him_diff hζ_dist
    have h_im_R0 : |ζ.im| < R₀ / 4 := by
      have : ρ / 16 ≤ 4 * R₀ / 16 := mul_le_mul_of_nonneg_right hρ₂ (by norm_num)
      linarith
    have h_re_diff : 15 / 4 * R₀ < G.factor * R₀ - |ζ.re| := by
      have h1 : 17 / 16 * ρ ≤ 17 / 4 * R₀ := by linarith
      have h2 : 8 * R₀ < G.factor * R₀ := by
        nlinarith [G.factor_large]
      linarith
    have h_slope : 2 * (15 / 4 * R₀) < G.slope * (G.factor * R₀ - |ζ.re|) := by
      have hs : 2 < G.slope := G.slope_large
      have hpos : 0 < 15 / 4 * R₀ := by linarith
      have hstep1 : 2 * (15 / 4 * R₀) < G.slope * (15 / 4 * R₀) :=
        mul_lt_mul_of_pos_right hs hpos
      have hstep2 : G.slope * (15 / 4 * R₀) ≤ G.slope * (G.factor * R₀ - |ζ.re|) :=
        mul_le_mul_of_nonneg_left h_re_diff.le (by linarith [G.slope_large])
      linarith
    linarith
  · have hob_q₀ : G.obstacle * q₀ < G.tilt / 4 * ρ := by
      have h1 : G.obstacle * q₀ < G.tilt / 4 * q₀ :=
        mul_lt_mul_of_pos_right G.obstacle_small hq0
      have h2 : G.tilt / 4 * q₀ < G.tilt / 4 * ρ :=
        mul_lt_mul_of_pos_left hqρ' (by linarith [G.tilt_positive])
      linarith
    have htilt_re : G.tilt * (15 / 16 * ρ) < G.tilt * |ζ.re| := by
      rw [habs_re]
      exact mul_lt_mul_of_pos_left hre_pos G.tilt_positive
    have h_lhs : G.obstacle * q₀ - G.tilt * |ζ.re| < - (11 / 16 * (G.tilt * ρ)) := by
      linarith
    have h_neg_im : - |ζ.im| ≤ (if upper then ζ.im else -ζ.im) := by
      cases upper
      · show - |ζ.im| ≤ -ζ.im
        linarith [le_abs_self ζ.im]
      · show - |ζ.im| ≤ ζ.im
        linarith [neg_abs_le ζ.im]
    have h_pad_tilt : G.padding / 2 * ρ ≤ G.tilt / 2 * ρ := by
      have : G.padding / 2 ≤ G.tilt / 2 := by linarith
      exact mul_le_mul_of_nonneg_right this hρ0.le
    have h_im_lower : - (G.tilt / 2 * ρ) < (if upper then ζ.im else -ζ.im) := by
      linarith
    have h_mid : - (11 / 16 * (G.tilt * ρ)) < - (G.tilt / 2 * ρ) := by
      have htρ : 0 < G.tilt * ρ := mul_pos G.tilt_positive hρ0
      linarith
    linarith

private lemma incrLink_farReal_working {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (A : AdditiveASlowCoefficientLibrary L) (upper : Bool) {q₀ R₀ : ℝ}
    (hq₀ : L.geometry.threshold < q₀) (hR₀ : 4 * q₀ < R₀) {z : ℂ}
    {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hz : z ∈ L.geometry.innerRoom upper q₀ R₀)
    (ha : a ∈ radialProfileBox S.slow (complexify S.parameterCenter) A.formal.profileRadius
      A.formal.parameterRadius R₀) {ρ : ℝ} (hqρ : 4 * q₀ < ρ) (hρ₂ : ρ ≤ 4 * R₀) :
    additiveAWorkingPoint L A.formal.profileRadius A.formal.parameterRadius upper q₀ R₀ (z, (ρ : ℂ), a) := by
  have hball : Metric.ball (ρ : ℂ) (L.geometry.padding / 2 * ‖(ρ : ℂ)‖) ⊆
      additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt q₀ R₀ upper :=
    incrLink_farReal_ball_subset L.geometry upper hq₀ hR₀ hqρ hρ₂
  have hq0 : 0 < q₀ := by linarith [L.geometry.threshold_large]
  have hR0 : 0 < R₀ := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hnorm_ρ : ‖(ρ : ℂ)‖ = ρ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hρ0.le]
  have hpad_pos : 0 < L.geometry.padding / 2 * ‖(ρ : ℂ)‖ := by
    rw [hnorm_ρ]
    exact mul_pos (half_pos L.geometry.padding_positive) hρ0
  have hpoly : (ρ : ℂ) ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
      L.geometry.tilt q₀ R₀ upper :=
    hball (Metric.mem_ball_self hpad_pos)
  exact ⟨⟨hz, Or.inl (Or.inl hpoly), ha⟩, hpoly, hball⟩

private lemma incrLink_last_profile {S : AdditiveASpec} (G : AdditiveLateralGeometry)
    (upper : Bool) (q' R : ℝ) (z ζ δ : ℂ) (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
    (hδ : a (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = δ)
    (hexq : Complex.exp (G.logarithm upper q' R z) = z)
    (hexz : Complex.exp (G.logarithm upper q' R ζ) = ζ) :
    lateralSlowProfiles G S.slow upper q' R (z, ζ, a) (Fin.last S.slow.count) = δ * z / ζ := by
  have hneg : ¬ ((0 : ℚ) < -1) := by norm_num
  have hexp : Complex.exp (((-1 : ℚ) : ℂ) * (G.logarithm upper q' R ζ - G.logarithm upper q' R z)) =
      z / ζ := by
    rw [show (((-1 : ℚ) : ℂ) * (G.logarithm upper q' R ζ - G.logarithm upper q' R z)) =
        G.logarithm upper q' R z - G.logarithm upper q' R ζ by push_cast; ring,
      Complex.exp_sub, hexq, hexz]
  unfold lateralSlowProfiles
  dsimp only
  rw [incrLink_weight_last, if_neg hneg, hδ, hexp]
  ring

private theorem incrLink_slowPart_hasDerivAt {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
    (upper : Bool) {q₀ R₀ : ℝ} (hq₀ : L.geometry.threshold < q₀) (hR₀ : 4 * q₀ < R₀) (δ q' ζ : ℂ)
    (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
    (hδ : a (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = δ)
    (hζ : (q', ζ, a) ∈ lateralPolygonDomain L upper q₀ R₀) (hre : 0 < ζ.re) :
    HasDerivAt (fun ζ' => slowPrimitivePart S (canonicalPrimitive L upper q₀ R₀) δ q' (q', ζ', a))
      (L.entry .slope upper q₀ R₀ (q', ζ, a) / ζ) ζ := by
  have hd1 : HasDerivAt (fun w' : ℂ => canonicalPrimitive L upper q₀ R₀ (q', w', a))
      (additiveALinearSlope L.geometry S upper q₀ R₀ (q', ζ, a) (L.graph upper q₀ R₀ (q', ζ, a))) ζ :=
    (canonicalPrimitive_spec L upper hq₀ hR₀).2 _ hζ
  have hslit : ζ ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  have hlog : HasDerivAt Complex.log ζ⁻¹ ζ := Complex.hasDerivAt_log hslit
  have hlin : HasDerivAt (fun w' : ℂ => w' + δ * q' * Complex.log w') (1 + δ * q' * ζ⁻¹) ζ :=
    (hasDerivAt_id ζ).add (hlog.const_mul (δ * q'))
  have hfull := hd1.sub (hlin.const_mul (S.sign : ℂ))
  have hexq : Complex.exp (L.geometry.logarithm upper q₀ R₀ q') = q' :=
    L.geometry.exponential upper q₀ R₀ q' hq₀ hR₀ (Or.inl (Or.inl hζ.1.1))
  have hexz : Complex.exp (L.geometry.logarithm upper q₀ R₀ ζ) = ζ :=
    L.geometry.exponential upper q₀ R₀ ζ hq₀ hR₀ (Or.inl (Or.inl hζ.2.1))
  have hlast := incrLink_last_profile L.geometry upper q₀ R₀ q' ζ δ a hδ hexq hexz
  refine hfull.congr_deriv ?_
  unfold additiveALinearSlope
  rw [hlast]
  simp only [AdditiveALateralLinearization.entry]
  ring

private lemma incrLink_mid_admissible {S : AdditiveASpec} (L : AdditiveALateralLinearization S) {q : ℂ}
    {Rb : ℝ} (h1 : L.geometry.threshold < ‖q‖) (h2 : 0 < ‖q‖) (h3 : 4 * L.geometry.threshold < Rb)
    (h4 : ‖q‖ < Rb) :
    InnerAdmissible L q ((max L.geometry.threshold (‖q‖ / 4) + min ‖q‖ (Rb / 4)) / 2) Rb := by
  have hA : max L.geometry.threshold (‖q‖ / 4) < min ‖q‖ (Rb / 4) :=
    max_lt (lt_min h1 (by linarith)) (lt_min (by linarith) (by linarith))
  have hB1 := le_max_left L.geometry.threshold (‖q‖ / 4)
  have hB2 := le_max_right L.geometry.threshold (‖q‖ / 4)
  have hC1 := min_le_left ‖q‖ (Rb / 4)
  have hC2 := min_le_right ‖q‖ (Rb / 4)
  unfold InnerAdmissible
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma incrLink_adm_mono {S : AdditiveASpec} {L : AdditiveALateralLinearization S} {q : ℂ}
    {q₀ R₁ R₀ : ℝ} (h : InnerAdmissible L q q₀ R₁) (hR : R₁ ≤ R₀) : InnerAdmissible L q q₀ R₀ := by
  unfold InnerAdmissible at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, lt_of_lt_of_le h.2.2.2 hR⟩

private lemma incrLink_polygon (G : AdditiveLateralGeometry) (upper : Bool) {q : ℂ} {α X : ℝ}
    (hre : 0 < q.re) (hα : 0 ≤ α) (hαt : α ≤ G.tilt / 64)
    (hs : -(α * q.re) < (if upper then q.im else -q.im)) (hq : 3 * ‖q‖ < X) :
    q ∈ additivePolygon G.factor G.slope G.obstacle G.tilt ‖q‖ (2 * X) upper := by
  have hx : q.re ≤ ‖q‖ := Complex.re_le_norm q
  have hy : |q.im| ≤ ‖q‖ := Complex.abs_im_le_norm q
  have hn : ‖q‖ ≤ |q.re| + |q.im| := Complex.norm_le_abs_re_add_abs_im q
  have hxa : |q.re| = q.re := abs_of_pos hre
  have hn0 : 0 ≤ ‖q‖ := norm_nonneg q
  have hG1 := G.factor_large
  have hG2 := G.slope_large
  have hG3 := G.obstacle_small
  have hG4 := G.obstacle_positive
  have hG5 := G.tilt_positive
  have hG6 := G.tilt_small
  have hX : 0 < X := by linarith
  have hxX : q.re < X / 3 := by linarith
  have hc1 : G.obstacle * (1 + α) + α < G.tilt := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · have h1 : 0 < G.factor * (2 * X) - |q.re| := by nlinarith
    have h2 : |q.im| < X := by linarith
    have h3 : X < G.slope * (G.factor * (2 * X) - |q.re|) := by nlinarith
    linarith
  · set s := (if upper then q.im else -q.im) with hsdef
    have habs : |q.im| = |s| := by
      rw [hsdef]
      cases upper <;> simp [abs_neg]
    rcases le_total 0 s with hs0 | hs0
    · rw [abs_of_nonneg hs0] at habs
      have hnorm : ‖q‖ ≤ q.re + s := by linarith
      have hm : G.obstacle * ‖q‖ ≤ G.obstacle * (q.re + s) :=
        mul_le_mul_of_nonneg_left hnorm hG4.le
      nlinarith [mul_pos hre (sub_pos.mpr hG5), mul_nonneg hs0 (by linarith : (0:ℝ) ≤ 1 - G.obstacle)]
    · rw [abs_of_nonpos hs0] at habs
      have hsneg : -(α * q.re) < s := hs
      have hnorm : ‖q‖ ≤ (1 + α) * q.re := by nlinarith
      have hm : G.obstacle * ‖q‖ ≤ G.obstacle * ((1 + α) * q.re) :=
        mul_le_mul_of_nonneg_left hnorm hG4.le
      nlinarith [mul_pos hre (sub_pos.mpr hc1)]

private lemma incrLink_real_polygon (G : AdditiveLateralGeometry) (upper : Bool) {q : ℂ} {R X : ℝ}
    (hqR : ‖q‖ < 2 * R) (hRX : R ≤ 8 * X) (hXR : X ≤ 8 * R) (hX : 0 < X) :
    (R : ℂ) ∈ additivePolygon G.factor G.slope G.obstacle G.tilt ‖q‖ (2 * X) upper := by
  have hRpos : 0 < R := by linarith
  have hRre : ((R : ℂ)).re = R := Complex.ofReal_re R
  have hRim : ((R : ℂ)).im = 0 := Complex.ofReal_im R
  have habsR : |((R : ℂ)).re| = R := by rw [hRre, abs_of_pos hRpos]
  have h1 : -G.factor * (2 * X) < ((R : ℂ)).re := by
    rw [hRre]
    have : 0 < G.factor * (2 * X) := mul_pos (by linarith [G.factor_large]) (by linarith)
    linarith
  have h2 : ((R : ℂ)).re < G.factor * (2 * X) := by
    rw [hRre]
    have : 8 * X < G.factor * (2 * X) := by
      have : 8 < G.factor * 2 := by linarith [G.factor_large]
      nlinarith
    linarith
  have h3 : |((R : ℂ)).im| < G.slope * (G.factor * (2 * X) - |((R : ℂ)).re|) := by
    rw [hRim, abs_zero, habsR]
    have hdiff : 0 < G.factor * (2 * X) - R := by
      have : R < G.factor * (2 * X) := by
        have : 8 * X < G.factor * (2 * X) := by
          have : 8 < G.factor * 2 := by linarith [G.factor_large]
          nlinarith
        linarith
      linarith
    have hs : 0 < G.slope := by linarith [G.slope_large]
    exact mul_pos hs hdiff
  have h4 : G.obstacle * ‖q‖ - G.tilt * |((R : ℂ)).re| < (if upper then ((R : ℂ)).im else -((R : ℂ)).im) := by
    rw [hRim, habsR]
    have hob : G.obstacle * ‖q‖ < G.tilt * R := by
      have hq2 : G.obstacle * ‖q‖ < G.obstacle * (2 * R) :=
        mul_lt_mul_of_pos_left hqR G.obstacle_positive
      have hob_tilt : 2 * G.obstacle < G.tilt := by linarith [G.obstacle_small, G.tilt_positive]
      have : G.obstacle * (2 * R) = (2 * G.obstacle) * R := by ring
      have : (2 * G.obstacle) * R < G.tilt * R := mul_lt_mul_of_pos_right hob_tilt hRpos
      linarith
    split_ifs <;> linarith
  exact ⟨h1, h2, h3, h4⟩

private lemma incrLink_poly_exp (c P : ℝ) (hc : 0 < c) {A : ℝ} (hA : 0 ≤ A) :
    (1 + A) ^ P * Real.exp (-c * A) ≤
      (2 / c) ^ ⌈P⌉₊ * ((⌈P⌉₊).factorial : ℝ) * Real.exp (c / 2) * Real.exp (-(c / 2) * A) := by
  have hc0 : c ≠ 0 := hc.ne'
  have hPN : P ≤ ((⌈P⌉₊ : ℕ) : ℝ) := Nat.le_ceil P
  have h1 : (1 + A) ^ P ≤ (1 + A) ^ ((⌈P⌉₊ : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hPN
  have h1' : (1 + A) ^ ((⌈P⌉₊ : ℕ) : ℝ) = (1 + A) ^ ⌈P⌉₊ := Real.rpow_natCast _ _
  have hu : 0 ≤ c / 2 * (1 + A) := mul_nonneg (by linarith) (by linarith)
  have h2 := Real.pow_div_factorial_le_exp _ hu ⌈P⌉₊
  have hf : (0:ℝ) < ((⌈P⌉₊).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hexp : Real.exp (c / 2 * (1 + A)) = Real.exp (c / 2) * Real.exp ((c / 2) * A) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : (c / 2 * (1 + A)) ^ ⌈P⌉₊ ≤
      ((⌈P⌉₊).factorial : ℝ) * (Real.exp (c / 2) * Real.exp ((c / 2) * A)) := by
    rw [div_le_iff₀ hf] at h2
    rw [← hexp]
    linarith [mul_comm (Real.exp (c / 2 * (1 + A))) ((⌈P⌉₊).factorial : ℝ)]
  have h4 : (1 + A) ^ ⌈P⌉₊ ≤
      (2 / c) ^ ⌈P⌉₊ * (((⌈P⌉₊).factorial : ℝ) * (Real.exp (c / 2) * Real.exp ((c / 2) * A))) := by
    have key : (1 + A) ^ ⌈P⌉₊ = (2 / c) ^ ⌈P⌉₊ * (c / 2 * (1 + A)) ^ ⌈P⌉₊ := by
      rw [← mul_pow]
      congr 1
      field_simp
    rw [key]
    exact mul_le_mul_of_nonneg_left h3 (pow_nonneg (div_nonneg (by norm_num) hc.le) _)
  have h5 : Real.exp ((c / 2) * A) * Real.exp (-c * A) = Real.exp (-(c / 2) * A) := by
    rw [← Real.exp_add]; ring_nf
  calc (1 + A) ^ P * Real.exp (-c * A) ≤ (1 + A) ^ ⌈P⌉₊ * Real.exp (-c * A) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        linarith [h1, h1']
    _ ≤ (2 / c) ^ ⌈P⌉₊ * (((⌈P⌉₊).factorial : ℝ) * (Real.exp (c / 2) * Real.exp ((c / 2) * A))) *
          Real.exp (-c * A) := mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg _)
    _ = (2 / c) ^ ⌈P⌉₊ * ((⌈P⌉₊).factorial : ℝ) * Real.exp (c / 2) * Real.exp (-(c / 2) * A) := by
        rw [← h5]; ring

private lemma incrLink_one_le_norm_exp_log_two {e : ℚ} (he : e < 0) :
    1 ≤ ‖Complex.exp (-(e : ℂ) * Complex.log 2)‖ := by
  rw [Complex.norm_exp]
  apply Real.one_le_exp
  have he' : (e : ℝ) < 0 := Rat.cast_lt_zero.mpr he
  have hre : (-(e : ℂ) * Complex.log 2).re = -(e : ℝ) * Real.log 2 := by
    simp [Complex.log_re]
  rw [hre]
  exact mul_nonneg (by linarith) (Real.log_nonneg (by norm_num))

private lemma incrLink_amp_eq {S : AdditiveASpec} {q Q z : ℂ} {d : ℕ} (hd : (d : ℂ) ≠ 0) (hq : q ≠ 0)
    (hQ : Q ≠ 0) (hz : z = chargeArguments d q Q 0) (y : AdditiveABoundedPoint S) (j : Fin S.slow.count)
    (he : 0 ≤ S.slow.exponent j)
    (hcast : ((innerPositivePower S j : ℕ) : ℂ) = (S.slow.exponent j : ℂ) * (d : ℂ)) :
    (passagePoint S (q, Q, y) q).2.2 (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) =
      (innerPoint S q z y).2.2 (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) := by
  subst hz
  show passageParameters S Q y.1 y.2.1 y.2.2.2 (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) =
    innerAmplitudes S q (chargeArguments d q Q 0) y (Fin.castAdd S.ordinaryDimension (Fin.castSucc j))
  rw [incrLink_pp_castSucc, incrLink_ia_castSucc, if_neg (not_lt.mpr he),
    if_neg (not_lt.mpr he)]
  rw [← incrLink_amp hd hq hQ (S.slow.exponent j) (innerPositivePower S j) hcast]

private lemma incrLink_box_of_dominated (T : SlowProfileList) {p : ℕ} (η : ComplexSpace p)
    (pr parR R : ℝ) (f g : ComplexSpace (T.count + 1 + p))
    (hcoord : ∀ i : Fin (T.count + 1),
      ‖f (Fin.castAdd p i) * (if 0 < additiveSlowWeight T i then (Real.rpow R (additiveSlowWeight T i : ℝ) : ℂ) else 1)‖ ≤
        ‖g (Fin.castAdd p i) * (if 0 < additiveSlowWeight T i then (Real.rpow R (additiveSlowWeight T i : ℝ) : ℂ) else 1)‖)
    (hnat : ∀ i : Fin p, f (Fin.natAdd (T.count + 1) i) = g (Fin.natAdd (T.count + 1) i))
    (hg : g ∈ radialProfileBox T η pr parR R) : f ∈ radialProfileBox T η pr parR R := by
  obtain ⟨h1, h2⟩ := hg
  refine ⟨lt_of_le_of_lt ?_ h1, ?_⟩
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    refine (hcoord i).trans ?_
    exact norm_le_pi_norm (fun k : Fin (T.count + 1) => g (Fin.castAdd p k) *
      (if 0 < additiveSlowWeight T k then (Real.rpow R (additiveSlowWeight T k : ℝ) : ℂ) else 1)) i
  · have hfun : (fun i : Fin p => f (Fin.natAdd (T.count + 1) i)) =
        (fun i : Fin p => g (Fin.natAdd (T.count + 1) i)) := funext hnat
    rw [hfun]
    exact h2

private lemma incrLink_action_cancel (S : AdditiveASpec) (Λ₁ Λ₂ : AdditiveLateralPoint S → ℂ)
    (δ q' ζ : ℂ) (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) :
    slowPrimitivePart S Λ₁ δ q' (q', ζ, a) - slowPrimitivePart S Λ₂ δ q' (q', ζ, a) =
      Λ₁ (q', ζ, a) - Λ₂ (q', ζ, a) := by
  dsimp only [slowPrimitivePart]
  ring

private lemma incrLink_deriv_diff {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (upper : Bool) {q₀ R_A R_B : ℝ} (hq₀ : L.geometry.threshold < q₀)
    (hA : 4 * q₀ < R_A) (hB : 4 * q₀ < R_B) (δ q' ζ : ℂ)
    (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
    (hδ : a (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = δ)
    (hdomA : (q', ζ, a) ∈ lateralPolygonDomain L upper q₀ R_A)
    (hdomB : (q', ζ, a) ∈ lateralPolygonDomain L upper q₀ R_B)
    (hre : 0 < ζ.re) :
    HasDerivAt (fun w => canonicalPrimitive L upper q₀ R_A (q', w, a) -
        canonicalPrimitive L upper q₀ R_B (q', w, a))
      ((L.entry .slope upper q₀ R_A (q', ζ, a) - L.entry .slope upper q₀ R_B (q', ζ, a)) / ζ) ζ := by
  have hdA := (canonicalPrimitive_spec L upper hq₀ hA).2 (q', ζ, a) hdomA
  have hdB := (canonicalPrimitive_spec L upper hq₀ hB).2 (q', ζ, a) hdomB
  have hd := hdA.sub hdB
  have hexqA : Complex.exp (L.geometry.logarithm upper q₀ R_A q') = q' :=
    L.geometry.exponential upper q₀ R_A q' hq₀ hA (Or.inl (Or.inl hdomA.1.1))
  have hexzA : Complex.exp (L.geometry.logarithm upper q₀ R_A ζ) = ζ :=
    L.geometry.exponential upper q₀ R_A ζ hq₀ hA (Or.inl (Or.inl hdomA.2.1))
  have hexqB : Complex.exp (L.geometry.logarithm upper q₀ R_B q') = q' :=
    L.geometry.exponential upper q₀ R_B q' hq₀ hB (Or.inl (Or.inl hdomB.1.1))
  have hexzB : Complex.exp (L.geometry.logarithm upper q₀ R_B ζ) = ζ :=
    L.geometry.exponential upper q₀ R_B ζ hq₀ hB (Or.inl (Or.inl hdomB.2.1))
  have hlastA := incrLink_last_profile L.geometry upper q₀ R_A q' ζ δ a hδ hexqA hexzA
  have hlastB := incrLink_last_profile L.geometry upper q₀ R_B q' ζ δ a hδ hexqB hexzB
  refine hd.congr_deriv ?_
  unfold additiveALinearSlope
  rw [hlastA, hlastB]
  simp only [AdditiveALateralLinearization.entry]
  ring

private lemma incrLink_slope_diff_le {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (upper : Bool) {q₀ R₁ R₂ : ℝ} (hq₀ : L.geometry.threshold < q₀)
    (h4q₀ : 4 * q₀ < R₁) (hR₁₂ : R₁ ≤ R₂)
    {z w : ℂ} {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hz : z ∈ L.geometry.innerRoom upper q₀ R₁)
    (hw : w ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt q₀ R₁ upper)
    (ha : a ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius L.parameterRadius R₂)
    (Kn c P : ℝ)
    (hgw : ‖L.graph upper q₀ R₁ (z, w, a) - L.graph upper q₀ R₂ (z, w, a)‖ ≤
      Kn * (1 + R₁) ^ P * Real.exp (-c * R₁)) :
    ‖L.entry .slope upper q₀ R₁ (z, w, a) - L.entry .slope upper q₀ R₂ (z, w, a)‖ ≤
      (16 * S.field.bound / S.stateRadius ^ 2) * (Kn * (1 + R₁) ^ P * Real.exp (-c * R₁)) := by
  have hq0 : 0 < q₀ := by linarith [L.geometry.threshold_large]
  have hR₂ : 4 * q₀ < R₂ := by linarith
  have hR₁1 : 1 ≤ R₁ := by linarith [L.geometry.threshold_large]
  obtain ⟨hboxsub, -⟩ := neighbor_box_facts S L.profileRadius_positive
    L.parameterRadius_positive hR₁1 hR₁₂
  obtain ⟨-, -, -, -, hmono⟩ := polygon_facts L.geometry upper hq0 h4q₀
  have hdom₁ : (z, w, a) ∈ additiveAParameterDomain L.geometry S L.profileRadius
      L.parameterRadius upper q₀ R₁ :=
    ⟨hz, Set.mem_union_left _ (Set.mem_union_left _ hw), hboxsub ha⟩
  have hdom₂ : (z, w, a) ∈ additiveAParameterDomain L.geometry S L.profileRadius
      L.parameterRadius upper q₀ R₂ :=
    ⟨⟨hmono R₂ hR₁₂ hz.1, hz.2.1, hz.2.2⟩,
      Set.mem_union_left _ (Set.mem_union_left _ (hmono R₂ hR₁₂ hw)), ha⟩
  have hagree := lateral_profiles_agree L.geometry S upper hq₀ h4q₀ hR₁₂ (x := (z, w, a)) hz.1 hw
  have hv₁ := L.graph_small upper q₀ R₁ (z, w, a) hq₀ h4q₀ hdom₁
  have hv₂ := L.graph_small upper q₀ R₂ (z, w, a) hq₀ hR₂ hdom₂
  have hrS : L.stateRadius < S.stateRadius / 4 := L.stateRadius_small
  have hr0 : 0 < L.stateRadius := L.stateRadius_positive
  have hlip := neighbor_slope_lipschitz L hq₀ h4q₀ hdom₁ (L.graph upper q₀ R₁ (z, w, a))
    (L.graph upper q₀ R₂ (z, w, a)) (by linarith) (by linarith)
  simp only [AdditiveALateralLinearization.entry]
  rw [← hagree.2.2.2.1]
  have hCpos : 0 ≤ 16 * S.field.bound / S.stateRadius ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) S.field.bound_positive.le) (sq_nonneg _)
  exact hlip.trans (mul_le_mul_of_nonneg_left hgw hCpos)

private lemma incrLink_segment1 {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (upper : Bool) {q₀ R_A R_B : ℝ} (hq₀ : L.geometry.threshold < q₀)
    (hA : 4 * q₀ < R_A) (hB : 4 * q₀ < R_B) (δ q : ℂ)
    (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
    (hδ : a (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = δ)
    (hq_pos : 0 < ‖q‖)
    (hpath : ∀ t ∈ Icc (0 : ℝ) 1,
      let ζ := (‖q‖ : ℂ) + (t : ℂ) * (q - ‖q‖)
      (q / 2, ζ, a) ∈ lateralPolygonDomain L upper q₀ R_A ∧
      (q / 2, ζ, a) ∈ lateralPolygonDomain L upper q₀ R_B ∧
      0 < ζ.re ∧ ‖q‖ / 2 ≤ ‖ζ‖)
    (C_diff : ℝ) (hC0 : 0 ≤ C_diff)
    (hbd : ∀ t ∈ Icc (0 : ℝ) 1,
      let ζ := (‖q‖ : ℂ) + (t : ℂ) * (q - ‖q‖)
      ‖L.entry .slope upper q₀ R_A (q / 2, ζ, a) - L.entry .slope upper q₀ R_B (q / 2, ζ, a)‖ ≤ C_diff) :
    ‖(canonicalPrimitive L upper q₀ R_A (q / 2, q, a) - canonicalPrimitive L upper q₀ R_B (q / 2, q, a)) -
      (canonicalPrimitive L upper q₀ R_A (q / 2, (‖q‖ : ℂ), a) - canonicalPrimitive L upper q₀ R_B (q / 2, (‖q‖ : ℂ), a))‖ ≤
      4 * C_diff := by
  set F : ℂ → ℂ := fun ζ => canonicalPrimitive L upper q₀ R_A (q / 2, ζ, a) -
      canonicalPrimitive L upper q₀ R_B (q / 2, ζ, a) with hF
  set γ : ℝ → ℂ := fun t => (‖q‖ : ℂ) + (t : ℂ) * (q - (‖q‖ : ℂ)) with hγ
  have hγd : ∀ t : ℝ, HasDerivAt γ (q - (‖q‖ : ℂ)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have h2 := (h1.mul_const (q - (‖q‖ : ℂ))).const_add (‖q‖ : ℂ)
    simpa [hγ] using h2
  have hG := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun t : ℝ => F (γ t))
    (f' := fun x : ℝ => (q - (‖q‖ : ℂ)) *
      ((L.entry .slope upper q₀ R_A (q / 2, γ x, a) - L.entry .slope upper q₀ R_B (q / 2, γ x, a)) / γ x))
    (C := 4 * C_diff)
    (fun x hx => by
      obtain ⟨hA', hB', hre', -⟩ := hpath x hx
      have hd := incrLink_deriv_diff L upper hq₀ hA hB δ (q / 2) (γ x) a hδ hA' hB' hre'
      exact (hd.scomp x (hγd x)).hasDerivWithinAt)
    (fun x hx => by
      have hx1 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
      obtain ⟨-, -, -, hnorm'⟩ := hpath x hx1
      have hb := hbd x hx1
      have hqlen : ‖q - (‖q‖ : ℂ)‖ ≤ 2 * ‖q‖ := by
        have := norm_sub_le q (‖q‖ : ℂ)
        rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg q)] at this
        linarith
      have hqhalf : 0 < ‖q‖ / 2 := by linarith
      have hdiv : ‖(L.entry .slope upper q₀ R_A (q / 2, γ x, a) -
          L.entry .slope upper q₀ R_B (q / 2, γ x, a)) / γ x‖ ≤ C_diff / (‖q‖ / 2) := by
        rw [norm_div]
        refine (div_le_div_of_nonneg_right hb (norm_nonneg _)).trans ?_
        exact div_le_div_of_nonneg_left hC0 hqhalf hnorm'
      rw [norm_mul]
      calc ‖q - (‖q‖ : ℂ)‖ * ‖_ / γ x‖ ≤ (2 * ‖q‖) * (C_diff / (‖q‖ / 2)) :=
            mul_le_mul hqlen hdiv (norm_nonneg _) (by positivity)
        _ = 4 * C_diff := by
          have hqne : ‖q‖ ≠ 0 := hq_pos.ne'
          field_simp [hqne]
          ring)
  have h1 := hG 1 ⟨zero_le_one, le_rfl⟩
  have hγ1 : γ 1 = q := by simp [hγ]
  have hγ0 : γ 0 = (‖q‖ : ℂ) := by simp [hγ]
  simp only [hγ1, hγ0, sub_zero, mul_one] at h1
  exact h1

private lemma incrLink_segment_real {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (upper : Bool) {q₀ R_A R_B : ℝ} (hq₀ : L.geometry.threshold < q₀)
    (hA : 4 * q₀ < R_A) (hB : 4 * q₀ < R_B) (δ : ℂ) (q : ℂ)
    (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
    (hδ : a (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = δ)
    {a₀ b₀ : ℝ} (ha₀b₀ : a₀ ≤ b₀) (ha₀_pos : 1 ≤ a₀)
    (hpath : ∀ s ∈ Icc a₀ b₀,
      (q / 2, (s : ℂ), a) ∈ lateralPolygonDomain L upper q₀ R_A ∧
      (q / 2, (s : ℂ), a) ∈ lateralPolygonDomain L upper q₀ R_B)
    (C_diff : ℝ) (hC0 : 0 ≤ C_diff)
    (hbd : ∀ s ∈ Icc a₀ b₀,
      ‖L.entry .slope upper q₀ R_A (q / 2, (s : ℂ), a) - L.entry .slope upper q₀ R_B (q / 2, (s : ℂ), a)‖ ≤ C_diff) :
    ‖(canonicalPrimitive L upper q₀ R_A (q / 2, (b₀ : ℂ), a) - canonicalPrimitive L upper q₀ R_B (q / 2, (b₀ : ℂ), a)) -
      (canonicalPrimitive L upper q₀ R_A (q / 2, (a₀ : ℂ), a) - canonicalPrimitive L upper q₀ R_B (q / 2, (a₀ : ℂ), a))‖ ≤
      C_diff * (b₀ - a₀) := by
  set F : ℂ → ℂ := fun ζ => canonicalPrimitive L upper q₀ R_A (q / 2, ζ, a) -
      canonicalPrimitive L upper q₀ R_B (q / 2, ζ, a) with hF
  have hG := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s : ℝ => F (s : ℂ))
    (f' := fun s : ℝ => (L.entry .slope upper q₀ R_A (q / 2, (s : ℂ), a) -
        L.entry .slope upper q₀ R_B (q / 2, (s : ℂ), a)) / (s : ℂ))
    (C := C_diff)
    (fun s hs => by
      obtain ⟨hA', hB'⟩ := hpath s hs
      have hre : 0 < ((s : ℂ)).re := by
        rw [Complex.ofReal_re]
        linarith [ha₀_pos, hs.1]
      have hd := incrLink_deriv_diff L upper hq₀ hA hB δ (q / 2) (s : ℂ) a hδ hA' hB' hre
      exact (hd.comp_ofReal).hasDerivWithinAt)
    (fun s hs => by
      have hs1 : s ∈ Icc a₀ b₀ := ⟨hs.1, hs.2.le⟩
      have hb := hbd s hs1
      have hs0 : 1 ≤ s := le_trans ha₀_pos hs.1
      have hnorm_s : 1 ≤ ‖(s : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        exact hs0
      rw [norm_div]
      have hspos : 0 < ‖(s : ℂ)‖ := lt_of_lt_of_le zero_lt_one hnorm_s
      rw [div_le_iff₀ hspos]
      calc ‖L.entry .slope upper q₀ R_A (q / 2, (s : ℂ), a) -
            L.entry .slope upper q₀ R_B (q / 2, (s : ℂ), a)‖ ≤ C_diff := hb
        _ = C_diff * 1 := by ring
        _ ≤ C_diff * ‖(s : ℂ)‖ := mul_le_mul_of_nonneg_left hnorm_s hC0)
  exact hG b₀ ⟨ha₀b₀, le_rfl⟩

private lemma incrLink_partial_eq {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {A : AdditiveASlowCoefficientLibrary L} (upper : Bool) {q₀ R_A R_B ρ : ℝ}
    (hq₀ : L.geometry.threshold < q₀) (hR_A : 4 * q₀ < R_A) (hR_B : 4 * q₀ < R_B)
    (hρ_pos : 0 < ρ)
    (q' : ℂ) (hq' : 0 < q'.re)
    (hq'A : q' ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt q₀ R_A upper)
    (hq'B : q' ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt q₀ R_B upper)
    (hpolyA : (ρ : ℂ) ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt q₀ R_A upper)
    (hpolyB : (ρ : ℂ) ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt q₀ R_B upper)
    (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) (J : ℕ) :
    additiveASlowPartial L A.formal.coefficient .slope J upper q₀ R_A (q', (ρ : ℂ), a) =
      additiveASlowPartial L A.formal.coefficient .slope J upper q₀ R_B (q', (ρ : ℂ), a) := by
  have hre : 0 < ((ρ : ℂ)).re := by rw [Complex.ofReal_re]; exact hρ_pos
  obtain ⟨hlogA, -, hargsA⟩ := lateralFormalArguments_principal (a := a) L upper hq₀ hR_A hq'A (Or.inl hq') hpolyA (Or.inl hre)
  obtain ⟨hlogB, -, hargsB⟩ := lateralFormalArguments_principal (a := a) L upper hq₀ hR_B hq'B (Or.inl hq') hpolyB (Or.inl hre)
  unfold additiveASlowPartial
  simp only [hlogA, hlogB, hargsA, hargsB]

private lemma incrLink_rem_eval (K : ℝ) (hK : 0 < K) (J : ℕ) {R₁ p : ℝ}
    (hR₁ : 0 < R₁) (hp : 0 < p) (hJ_le : (J : ℝ) ≤ p * R₁) (hKp : K * p ≤ 1 / 2) :
    K ^ (J + 1) * (J.factorial : ℝ) * R₁ ^ (- (J : ℝ)) ≤ K * (1 / 2) ^ J := by
  have hK0 : 0 ≤ K := hK.le
  have hfact : (J.factorial : ℝ) ≤ (J : ℝ) ^ J := by exact_mod_cast Nat.factorial_le_pow J
  have hRpow : R₁ ^ (- (J : ℝ)) = (R₁ ^ J)⁻¹ := by
    rw [Real.rpow_neg hR₁.le, Real.rpow_natCast]
  have hpow : (J : ℝ) ^ J * (R₁ ^ J)⁻¹ = ((J : ℝ) / R₁) ^ J := by
    rw [← div_eq_mul_inv, div_pow]
  have hJ_R : (J : ℝ) / R₁ ≤ p := (div_le_iff₀ hR₁).mpr hJ_le
  have hprod : K * ((J : ℝ) / R₁) ≤ 1 / 2 := by
    calc K * ((J : ℝ) / R₁) ≤ K * p := mul_le_mul_of_nonneg_left hJ_R hK0
      _ ≤ 1 / 2 := hKp
  have hpow_le : (K * ((J : ℝ) / R₁)) ^ J ≤ (1 / 2) ^ J := by
    apply pow_le_pow_left₀ (by positivity) hprod
  calc K ^ (J + 1) * (J.factorial : ℝ) * R₁ ^ (- (J : ℝ))
      = K * (K ^ J * (J.factorial : ℝ) * R₁ ^ (- (J : ℝ))) := by ring
    _ ≤ K * (K ^ J * ((J : ℝ) ^ J) * R₁ ^ (- (J : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ hK0
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hR₁.le _)
      apply mul_le_mul_of_nonneg_left hfact (pow_nonneg hK0 _)
    _ = K * (K * ((J : ℝ) / R₁)) ^ J := by
      rw [hRpow]
      congr 1
      rw [mul_assoc, hpow, ← mul_pow]
    _ ≤ K * (1 / 2) ^ J := mul_le_mul_of_nonneg_left hpow_le hK0

private lemma incrLink_real_mem_polygon (G : AdditiveLateralGeometry) (upper : Bool) {q₀ R₀ s : ℝ}
    (hq₀ : G.threshold < q₀) (hR₀ : 4 * q₀ < R₀)
    (hqs : 4 * q₀ < s) (hsR : s ≤ 4 * R₀) :
    (s : ℂ) ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q₀ R₀ upper := by
  have hs0 : 0 < s := by linarith [G.threshold_large]
  have hnorm : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs0.le]
  have hrad : 0 < G.padding / 2 * ‖(s : ℂ)‖ := by
    rw [hnorm]
    exact mul_pos (half_pos G.padding_positive) hs0
  exact incrLink_farReal_ball_subset G upper hq₀ hR₀ hqs hsR (Metric.mem_ball_self hrad)

private lemma incrLink_pow_half_le (p R₁ : ℝ) (hp : 0 < p) (hR₁ : 1 / p ≤ R₁) :
    ((1 / 2 : ℝ) ^ ⌊p * R₁⌋₊) ≤ 2 * Real.exp (- (p * Real.log 2) * R₁) := by
  have hpR₁ : 1 ≤ p * R₁ := by
    have h := (div_le_iff₀ hp).mp hR₁
    rwa [mul_comm] at h
  set J := ⌊p * R₁⌋₊
  have hJ : p * R₁ - 1 ≤ (J : ℝ) := (Nat.sub_one_lt_floor (p * R₁)).le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2pow : (2 : ℝ) ^ J = Real.exp ((J : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hpow : ((1 / 2 : ℝ) ^ J) = Real.exp (- (J : ℝ) * Real.log 2) := by
    have h2 : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    rw [h2, inv_pow, h2pow, ← Real.exp_neg]
    congr 1
    ring
  rw [hpow]
  have hle : - (J : ℝ) * Real.log 2 ≤ Real.log 2 - p * Real.log 2 * R₁ := by
    nlinarith
  have hexp := Real.exp_le_exp.mpr hle
  have hsplit : Real.exp (Real.log 2 - p * Real.log 2 * R₁) =
      2 * Real.exp (- (p * Real.log 2) * R₁) := by
    rw [show Real.log 2 - p * Real.log 2 * R₁ = Real.log 2 + (- (p * Real.log 2) * R₁) by ring]
    rw [Real.exp_add, Real.exp_log (by norm_num)]
  exact hexp.trans (le_of_eq hsplit)

private lemma incrLink_segment2a {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (upper : Bool) {q₀ R_A R_B : ℝ} (hq₀ : L.geometry.threshold < q₀)
    (hA : 4 * q₀ < R_A) (hB : 4 * q₀ < R_B) (δ : ℂ) (q : ℂ)
    (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
    (hδ : a (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = δ)
    {a₀ b₀ R₁ : ℝ} (ha₀ : 1 ≤ a₀) (hab : a₀ ≤ b₀) (hb₀ : b₀ ≤ R₁)
    (hpath : ∀ s ∈ Icc a₀ b₀,
      (q / 2, (s : ℂ), a) ∈ lateralPolygonDomain L upper q₀ R_A ∧
      (q / 2, (s : ℂ), a) ∈ lateralPolygonDomain L upper q₀ R_B)
    (C_diff : ℝ) (hC0 : 0 ≤ C_diff)
    (hbd : ∀ s ∈ Icc a₀ b₀,
      ‖L.entry .slope upper q₀ R_A (q / 2, (s : ℂ), a) - L.entry .slope upper q₀ R_B (q / 2, (s : ℂ), a)‖ ≤ C_diff) :
    ‖(canonicalPrimitive L upper q₀ R_A (q / 2, (b₀ : ℂ), a) - canonicalPrimitive L upper q₀ R_B (q / 2, (b₀ : ℂ), a)) -
      (canonicalPrimitive L upper q₀ R_A (q / 2, (a₀ : ℂ), a) - canonicalPrimitive L upper q₀ R_B (q / 2, (a₀ : ℂ), a))‖ ≤
      C_diff * R₁ := by
  have h := incrLink_segment_real L upper hq₀ hA hB δ q a hδ hab ha₀ hpath C_diff hC0 hbd
  refine h.trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith) hC0

private lemma incrLink_segment2b {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {A : AdditiveASlowCoefficientLibrary L} (upper : Bool) {q₀ R_A R_B : ℝ}
    (hq₀ : L.geometry.threshold < q₀) (hA : 4 * q₀ < R_A) (hB : 4 * q₀ < R_B) (δ : ℂ) (q : ℂ)
    (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
    (hδ : a (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = δ)
    (hreh : 0 < (q / 2).re)
    {R₁ R : ℝ} (h1 : 1 ≤ R₁) (hR₁R : R₁ ≤ R) (h4q₀ : 4 * q₀ < R₁)
    (hRA : R ≤ 4 * R_A) (hRB : R ≤ 4 * R_B)
    (hz : q / 2 ∈ L.geometry.innerRoom upper q₀ R_A ∧ q / 2 ∈ L.geometry.innerRoom upper q₀ R_B)
    (haA : a ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius L.parameterRadius R_A)
    (haB : a ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius L.parameterRadius R_B)
    (haA_formal : a ∈ radialProfileBox S.slow (complexify S.parameterCenter) A.formal.profileRadius A.formal.parameterRadius R_A)
    (haB_formal : a ∈ radialProfileBox S.slow (complexify S.parameterCenter) A.formal.profileRadius A.formal.parameterRadius R_B)
    (K c p : ℝ) (hK : 0 < K) (hp : 0 < p) (hKp : K * p ≤ 1 / 2) (hpc : p ≤ c)
    (hrem : ∀ upper' q' R' x word (J' : ℕ), L.geometry.threshold < q' → 4 * q' < R' →
      word.length ≤ 0 → 1 ≤ J' → (J' : ℝ) ≤ c * ‖x.2.1‖ →
      additiveAWorkingPoint L A.formal.profileRadius A.formal.parameterRadius upper' q' R' x →
      ‖complexProfileJet word (fun z => L.entry .slope upper' q' R' (x.1, x.2.1, z) -
        additiveASlowPartial L A.formal.coefficient .slope J' upper' q' R' (x.1, x.2.1, z)) x.2.2‖ ≤
        K ^ (J' + 1) * (J'.factorial : ℝ) * Real.rpow ‖x.2.1‖ ((radialJetWeight S.slow word : ℝ) - (J' : ℝ)))
    (hJ1 : 1 ≤ ⌊p * R₁⌋₊) :
    ‖(canonicalPrimitive L upper q₀ R_A (q / 2, (R : ℂ), a) - canonicalPrimitive L upper q₀ R_B (q / 2, (R : ℂ), a)) -
      (canonicalPrimitive L upper q₀ R_A (q / 2, (R₁ : ℂ), a) - canonicalPrimitive L upper q₀ R_B (q / 2, (R₁ : ℂ), a))‖ ≤
      (2 * K * (1 / 2) ^ ⌊p * R₁⌋₊) * (R - R₁) := by
  set J := ⌊p * R₁⌋₊ with hJdef
  have hR₁pos : 0 < R₁ := by linarith
  have hJ_le : (J : ℝ) ≤ p * R₁ := Nat.floor_le (by positivity)
  have hJ_rem : K ^ (J + 1) * (J.factorial : ℝ) * R₁ ^ (- (J : ℝ)) ≤ K * (1 / 2) ^ J :=
    incrLink_rem_eval K hK J hR₁pos hp hJ_le hKp
  have hpath : ∀ s ∈ Icc R₁ R,
      (q / 2, (s : ℂ), a) ∈ lateralPolygonDomain L upper q₀ R_A ∧
      (q / 2, (s : ℂ), a) ∈ lateralPolygonDomain L upper q₀ R_B := by
    intro s hs
    have hs_pos : 0 < s := by linarith [hs.1]
    have h4q0_s : 4 * q₀ < s := lt_of_lt_of_le h4q₀ hs.1
    have hs_RA : s ≤ 4 * R_A := le_trans hs.2 hRA
    have hs_RB : s ≤ 4 * R_B := le_trans hs.2 hRB
    have hpolyA := incrLink_real_mem_polygon L.geometry upper hq₀ hA h4q0_s hs_RA
    have hpolyB := incrLink_real_mem_polygon L.geometry upper hq₀ hB h4q0_s hs_RB
    exact ⟨⟨hz.1, hpolyA, haA⟩, ⟨hz.2, hpolyB, haB⟩⟩
  have hbd : ∀ s ∈ Icc R₁ R,
      ‖L.entry .slope upper q₀ R_A (q / 2, (s : ℂ), a) - L.entry .slope upper q₀ R_B (q / 2, (s : ℂ), a)‖ ≤
        2 * K * (1 / 2) ^ J := by
    intro s hs
    have hs_pos : 0 < s := by linarith [hs.1]
    have h4q0_s : 4 * q₀ < s := lt_of_lt_of_le h4q₀ hs.1
    have hs_RA : s ≤ 4 * R_A := le_trans hs.2 hRA
    have hs_RB : s ≤ 4 * R_B := le_trans hs.2 hRB
    have hworkA := incrLink_farReal_working L A upper hq₀ hA hz.1 haA_formal h4q0_s hs_RA
    have hworkB := incrLink_farReal_working L A upper hq₀ hB hz.2 haB_formal h4q0_s hs_RB
    have hnorm_s : ‖((s : ℂ))‖ = s := by
      rw [Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    have hJs : (J : ℝ) ≤ c * ‖(s : ℂ)‖ := by
      rw [hnorm_s]
      calc (J : ℝ) ≤ p * R₁ := hJ_le
        _ ≤ p * s := mul_le_mul_of_nonneg_left hs.1 hp.le
        _ ≤ c * s := mul_le_mul_of_nonneg_right hpc hs_pos.le
    have hrA := hrem upper q₀ R_A (q / 2, (s : ℂ), a) [] J hq₀ hA le_rfl hJ1 hJs hworkA
    have hrB := hrem upper q₀ R_B (q / 2, (s : ℂ), a) [] J hq₀ hB le_rfl hJ1 hJs hworkB
    simp only [complexProfileJet, radialJetWeight, List.map_nil, List.sum_nil, Rat.cast_zero,
      zero_sub] at hrA hrB
    have hpart := incrLink_partial_eq L (A := A) upper hq₀ hA hB hs_pos (q / 2) hreh
      hz.1.1 hz.2.1 hworkA.2.1 hworkB.2.1 a J
    have hpow_le : s ^ (- (J : ℝ)) ≤ R₁ ^ (- (J : ℝ)) := by
      have hR₁_le_s : R₁ ≤ s := hs.1
      have h1 : R₁ ^ J ≤ s ^ J := pow_le_pow_left₀ hR₁pos.le hR₁_le_s J
      have h2 : (s ^ J)⁻¹ ≤ (R₁ ^ J)⁻¹ :=
        (inv_le_inv₀ (pow_pos hs_pos J) (pow_pos hR₁pos J)).mpr h1
      rw [Real.rpow_neg hs_pos.le, Real.rpow_natCast, Real.rpow_neg hR₁pos.le, Real.rpow_natCast]
      exact h2
    rw [hnorm_s] at hrA hrB
    calc ‖L.entry .slope upper q₀ R_A (q / 2, (s : ℂ), a) - L.entry .slope upper q₀ R_B (q / 2, (s : ℂ), a)‖
        = ‖(L.entry .slope upper q₀ R_A (q / 2, (s : ℂ), a) - additiveASlowPartial L A.formal.coefficient .slope J upper q₀ R_A (q / 2, (s : ℂ), a)) -
            (L.entry .slope upper q₀ R_B (q / 2, (s : ℂ), a) - additiveASlowPartial L A.formal.coefficient .slope J upper q₀ R_B (q / 2, (s : ℂ), a))‖ := by
          rw [hpart]; ring_nf
      _ ≤ ‖L.entry .slope upper q₀ R_A (q / 2, (s : ℂ), a) - additiveASlowPartial L A.formal.coefficient .slope J upper q₀ R_A (q / 2, (s : ℂ), a)‖ +
          ‖L.entry .slope upper q₀ R_B (q / 2, (s : ℂ), a) - additiveASlowPartial L A.formal.coefficient .slope J upper q₀ R_B (q / 2, (s : ℂ), a)‖ :=
        norm_sub_le _ _
      _ ≤ (K ^ (J + 1) * (J.factorial : ℝ) * s ^ (- (J : ℝ))) +
          (K ^ (J + 1) * (J.factorial : ℝ) * s ^ (- (J : ℝ))) := add_le_add hrA hrB
      _ = 2 * (K ^ (J + 1) * (J.factorial : ℝ) * s ^ (- (J : ℝ))) := by ring
      _ ≤ 2 * (K ^ (J + 1) * (J.factorial : ℝ) * R₁ ^ (- (J : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul_of_nonneg_left hpow_le
        exact mul_nonneg (pow_nonneg hK.le _) (by positivity)
      _ ≤ 2 * (K * (1 / 2) ^ J) := mul_le_mul_of_nonneg_left hJ_rem (by norm_num)
      _ = 2 * K * (1 / 2) ^ J := by ring
  have hC0 : 0 ≤ 2 * K * (1 / 2) ^ J := by positivity
  exact incrLink_segment_real L upper hq₀ hA hB δ q a hδ hR₁R h1 hpath _ hC0 hbd

private lemma incrLink_polygon_mono_inner (G : AdditiveLateralGeometry) (upper : Bool) {q₁ q₂ R : ℝ}
    (hq : q₁ ≤ q₂) {w : ℂ} (hw : w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q₂ R upper) :
    w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q₁ R upper := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  have hobs : G.obstacle * q₁ ≤ G.obstacle * q₂ :=
    mul_le_mul_of_nonneg_left hq G.obstacle_positive.le
  exact ⟨h1, h2, h3, lt_of_le_of_lt (by linarith) h4⟩

private lemma incrLink_a1_box {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
    {q Q : ℂ} (hq0 : q ≠ 0) (hQ0 : Q ≠ 0) (y : AdditiveABoundedPoint S)
    {R₀ : ℝ} (ha : innerAmplitudes S q (chargeArguments (additiveASlowDenominator S) q Q 0) y ∈
      radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius L.parameterRadius R₀) :
    passageParameters S Q y.1 y.2.1 y.2.2.2 ∈
      radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius L.parameterRadius R₀ := by
  have hdC : ((additiveASlowDenominator S : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (additiveASlowDenominator_pos S).ne'
  refine incrLink_box_of_dominated S.slow (complexify S.parameterCenter) L.profileRadius
    L.parameterRadius R₀ _ _ ?_ ?_ ha
  · intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · rw [incrLink_weight_castSucc]
      rcases lt_or_ge (S.slow.exponent j) 0 with he | he
      · have hnp : ¬ 0 < S.slow.exponent j := by linarith
        have hf : passageParameters S Q y.1 y.2.1 y.2.2.2 (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) = y.2.1 j := by
          rw [incrLink_pp_castSucc, if_pos he, mul_one]
        have hg : innerAmplitudes S q (chargeArguments (additiveASlowDenominator S) q Q 0) y
            (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) =
            y.2.1 j * Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log 2) := by
          rw [incrLink_ia_castSucc, if_pos he]
        rw [hf, hg, if_neg hnp]
        simp only [mul_one, norm_mul]
        exact le_mul_of_one_le_right (norm_nonneg _) (incrLink_one_le_norm_exp_log_two he)
      · have heq : passageParameters S Q y.1 y.2.1 y.2.2.2 (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) =
            innerAmplitudes S q (chargeArguments (additiveASlowDenominator S) q Q 0) y
              (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) := by
          show passageParameters S Q y.1 y.2.1 y.2.2.2 _ = innerAmplitudes S q (chargeArguments (additiveASlowDenominator S) q Q 0) y _
          rw [incrLink_pp_castSucc, incrLink_ia_castSucc, if_neg (not_lt.mpr he), if_neg (not_lt.mpr he)]
          rw [← incrLink_amp hdC hq0 hQ0 (S.slow.exponent j) (innerPositivePower S j) (incrLink_pos_cast S j he)]
        rw [heq]
    · have hneg1 : ¬ (0 : ℚ) < -1 := by norm_num
      rw [incrLink_weight_last, if_neg hneg1]
      have hf : passageParameters S Q y.1 y.2.1 y.2.2.2 (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = y.1 :=
        incrLink_pp_last Q y.1 y.2.1 y.2.2.2
      have hg : innerAmplitudes S q (chargeArguments (additiveASlowDenominator S) q Q 0) y
          (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = 2 * y.1 :=
        incrLink_ia_last q (chargeArguments (additiveASlowDenominator S) q Q 0) y
      rw [hf, hg]
      simp only [mul_one, norm_mul]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2]
      linarith [norm_nonneg y.1]
  · intro k
    show passageParameters S Q y.1 y.2.1 y.2.2.2 _ = innerAmplitudes S q (chargeArguments (additiveASlowDenominator S) q Q 0) y _
    simp [passageParameters, innerAmplitudes]

private lemma incrLink_uIcc_subset (q_norm R R₁ : ℝ) (hq_nonneg : 0 ≤ q_norm) (hqR₁ : q_norm < R₁) :
    Set.Icc (min q_norm (min R R₁)) (max q_norm (min R R₁)) ⊆ Set.uIcc R q_norm := by
  intro s hs
  rw [Set.uIcc_comm]
  rcases le_total R R₁ with h | h
  · rw [min_eq_left h] at hs
    exact hs
  · rw [min_eq_right h] at hs
    have hqR : q_norm < R := lt_of_lt_of_le hqR₁ h
    rw [min_eq_left hqR₁.le, max_eq_right hqR₁.le] at hs
    rw [Set.uIcc, min_eq_left hqR.le, max_eq_right hqR.le]
    exact ⟨hs.1, le_trans hs.2 h⟩

private lemma incrLink_real_polygon_of_mem (G : AdditiveLateralGeometry) (upper : Bool) {q₀ R_orig R_new s : ℝ}
    (hG_factor : 1 < G.factor) (hG_slope : 0 < G.slope)
    (hs_pos : 0 < s) (hs_le : s ≤ R_new) (hR_new : 0 < R_new)
    (hmem : (s : ℂ) ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q₀ R_orig upper) :
    (s : ℂ) ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q₀ R_new upper := by
  obtain ⟨-, -, -, h4⟩ := hmem
  have hre : (s : ℂ).re = s := rfl
  have him : (s : ℂ).im = 0 := rfl
  have hs_lt : s < G.factor * R_new := by
    calc s ≤ R_new := hs_le
      _ = 1 * R_new := by ring
      _ < G.factor * R_new := mul_lt_mul_of_pos_right hG_factor hR_new
  have hneg : -G.factor * R_new < (s : ℂ).re := by
    rw [hre]
    have : 0 < G.factor * R_new := mul_pos (by linarith) hR_new
    linarith
  refine ⟨hneg, hs_lt, ?_, ?_⟩
  · rw [him, abs_zero]
    have : 0 < G.slope * (G.factor * R_new - |(s : ℂ).re|) := by
      rw [hre, abs_of_pos hs_pos]
      exact mul_pos hG_slope (by linarith)
    exact this
  · exact h4

private lemma incrLink_lin_exp (c : ℝ) (hc : 0 < c) {x : ℝ} (hx : 0 ≤ x) :
    x * Real.exp (-c * x) ≤ (2 / c) * Real.exp (c / 2) * Real.exp (-(c / 2) * x) := by
  have h := incrLink_poly_exp c 1 hc hx
  have hceil : ⌈(1 : ℝ)⌉₊ = 1 := Nat.ceil_one
  have hfac : ((1 : ℕ).factorial : ℝ) = 1 := by norm_num
  have hone : (1 + x) ^ (1 : ℝ) = 1 + x := Real.rpow_one (1 + x)
  have hpow : (2 / c) ^ 1 * (1 : ℝ) = 2 / c := by ring
  rw [hceil, hfac, hone] at h
  rw [hpow] at h
  calc x * Real.exp (-c * x)
      ≤ (1 + x) * Real.exp (-c * x) := by
        apply mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
    _ ≤ (2 / c) * Real.exp (c / 2) * Real.exp (-(c / 2) * x) := h

set_option maxHeartbeats 800000 in
/-- At a clock pair of the wide clock room and an anchor comparable to `‖Q‖`, the actual normalized slow increment at the inner
endpoint (moduli `‖q‖, 2 ‖Q‖`, inner clock `q`) is the increment at the inner point at the profile ratio `(q/Q)^{1/d}`, up to `e^{-c ‖Q‖}`.
Proof sketch. At `z := chargeArguments d q Q 0` the normalizations agree exactly (`innerUnitAmplitudes S q z y = passageParameters
S Q δ χ η`: `z^{d e} q^{-e} = Q^{-e}`). Primitive parts: `slowIncrement_congr` at the outer modulus `2 ‖Q‖` from `(‖q‖, x.1 = q, δ)` to
`(q₀, x.1 = q/2, 2δ)` (`q₀` admissible for `2 ‖Q‖` and `innerOuterModulus L R`, as in `innerEntry_link`); then outer moduli `2 ‖Q‖` vs
`R₀ := innerOuterModulus L R` (ratio `≤ 16`): the increments are `-∫_{[q, R]} b(ζ)/ζ dζ` plus action terms that agree, and the state
slopes `b` at the two outer moduli are compared on two parts of the path (the path reaches `ζ = R`, up to
`4 R₁`, `R₁ := min (2 ‖Q‖) R₀`, beyond the range `‖w‖ ≤ R₁` of `lateral_graph_anchor_wide`). (a) Points with `‖ζ‖ ≤ R₁` (the arc and the
real part below `R₁`): the graphs by `lateral_graph_anchor_wide` at the points of `incrPath_geometry`, and a Cauchy estimate of the field in
the state for `additiveAStateSlope`, give `≤ C (1 + R₁)^P e^{-c R₁}`. (b) Real points `ζ ∈ [R₁, R]` (only when `R > R₁`, so `R₁ ≥ R/4`):
both are working points (`farReal_working`, at each pair of moduli), and `A.formal.lateral_remainder .slope 0` with `J := ⌊p R₁⌋`
(`J ≤ c ζ`) puts both slopes within `K^{J+1} J! ζ^{-J} ≤ K (K p)^J` of the same formal partial sum (the lateral formal arguments are the
principal ones on the real axis, `lateralFormalArguments_principal`, and the positive amplitudes agree at `z = (q/Q)^{1/d}`): `≤ e^{-c' R₁}`
for `p ≤ 1/(2K)`. The path has length `≤ 3 R`, `‖ζ‖ ≥ ‖q‖/5`, `R₁ ≥ ‖Q‖/4`.
Source: `06-additive.tex:813–826,1065–1078`. -/
theorem incrEntry_link {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {θ₀ s₀ α₀ κ : ℝ}
    (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) (hs₀ : 1 ≤ s₀) (hα₀ : 0 < α₀)
    (hα₀t : α₀ ≤ L.geometry.tilt / 64) (hκ : 0 < κ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) (upper : Bool) (ε : ℝ) :
    let d := additiveASlowDenominator S
    let r := additiveAChargeRadius d
    let room := additiveAChargeRoom C κ
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius))
    ∃ T decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T < ‖Q‖ →
        ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
          ‖slowChargeIncrement P upper ε R q Q (additiveAComplexBoundedCLM C w) q - incrEntry P upper ε R q (chargeArguments d q Q 0) (additiveAComplexBoundedCLM C w)‖ ≤
            constant * Real.exp (-(decay * ‖Q‖)) := by
  intro d r room
  obtain ⟨Kn, c_gw, P_gw, hKn, hc_gw, -, hanchor⟩ := lateral_graph_anchor_wide L
  obtain ⟨K_rem, c_rem, hK_rem, hc_rem, hrem⟩ := A.formal.lateral_remainder .slope 0
  set p := min (c_rem / 4) (1 / (2 * K_rem)) with hpdef
  have hp : 0 < p := lt_min (by positivity) (by positivity)
  have hpc : p ≤ c_rem := (min_le_left _ _).trans (by linarith)
  have hpK : K_rem * p ≤ 1 / 2 := by
    calc K_rem * p ≤ K_rem * (1 / (2 * K_rem)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hK_rem.le
      _ = 1 / 2 := by field_simp
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set d_rem := p * Real.log 2 with hd_rem_def
  have hd_rem : 0 < d_rem := mul_pos hp hlog2
  set M_gw := (4 / c_gw) ^ ⌈P_gw⌉₊ * ((⌈P_gw⌉₊).factorial : ℝ) * Real.exp (c_gw / 4) with hM_gw_def
  have hM_gw : 0 < M_gw := mul_pos (mul_pos (pow_pos (by positivity) _) (by exact_mod_cast Nat.factorial_pos _)) (Real.exp_pos _)
  set M_lin := (8 / c_gw) * Real.exp (c_gw / 8) with hM_lin_def
  have hM_lin : 0 < M_lin := mul_pos (div_pos (by norm_num) hc_gw) (Real.exp_pos _)
  set M_rem := (4 / d_rem) * Real.exp (d_rem / 4) with hM_rem_def
  have hM_rem : 0 < M_rem := mul_pos (div_pos (by norm_num) hd_rem) (Real.exp_pos _)
  set C_slope := 16 * S.field.bound / S.stateRadius ^ 2 with hC_slope_def
  have hC_slope : 0 < C_slope := div_pos (mul_pos (by norm_num) S.field.bound_positive) (sq_pos_of_ne_zero S.stateRadius_positive.ne')
  set decay := min (c_gw / 32) (d_rem / 8) with hdecay_def
  have hdecay : 0 < decay := lt_min (by positivity) (by positivity)
  set constant := 4 * C_slope * Kn * M_gw + C_slope * Kn * M_gw * M_lin + 128 * K_rem * M_rem with hconstant_def
  have hconstant : 0 < constant := by positivity
  set T := max (16 * L.geometry.threshold + 32) (4 / p + 1) with hT_def
  have hthr_pos : 1 < L.geometry.threshold := L.geometry.threshold_large
  have hT_thr : 16 * L.geometry.threshold + 32 ≤ T := le_max_left _ _
  have hT_p : 4 / p + 1 ≤ T := le_max_right _ _
  refine ⟨T, decay, constant, hdecay, hconstant, ?_⟩
  intro q Q hqQ hT w hw R hQR hRQ hqR
  simp only [additiveWideClockRoom, Set.mem_setOf_eq] at hqQ
  obtain ⟨hqθ, hq3, -, hs, -⟩ := hqQ
  have hre : 0 < q.re := by linarith [le_max_left 1 L.geometry.threshold]
  have hthr_re : L.geometry.threshold < q.re := by linarith [le_max_right 1 L.geometry.threshold]
  have hq0 : q ≠ 0 := by rintro rfl; simp at hre
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hthq : L.geometry.threshold < ‖q‖ := lt_of_lt_of_le hthr_re (Complex.re_le_norm q)
  have hXpos : 0 < ‖Q‖ := by linarith [le_max_left (16 * L.geometry.threshold + 32) (4 / p + 1)]
  have hQ0 : Q ≠ 0 := norm_pos_iff.mp hXpos
  have hdpos : 0 < d := additiveASlowDenominator_pos S
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hRlo : ‖Q‖ ≤ 8 * R := by linarith
  have hR0 : innerOuterModulus L R = 2 * R := by
    unfold innerOuterModulus
    exact max_eq_left (by linarith)
  have hRhi : R ≤ 8 * ‖Q‖ := by linarith
  have hqX : ‖q‖ < ‖Q‖ := by linarith
  have hRpos : 0 < R := by linarith
  have h1q : 1 ≤ ‖q‖ := by linarith [le_max_left 1 L.geometry.threshold, Complex.re_le_norm q]
  have h1R : 1 ≤ R := by linarith
  have hzn : ‖chargeArguments d q Q 0‖ ^ d = ‖q‖ / ‖Q‖ := by
    rw [← norm_pow, incrLink_chargeArguments_pow hdC hq0 hQ0, norm_div]
  have hz1 : ‖chargeArguments d q Q 0‖ < 1 := by
    by_contra hcon
    push_neg at hcon
    have h1 : (1 : ℝ) ≤ ‖chargeArguments d q Q 0‖ ^ d := one_le_pow₀ hcon
    rw [hzn, le_div_iff₀ hXpos, one_mul] at h1
    linarith
  have hr : r = 16 * (d : ℝ) + 32 := rfl
  have hInRoom : q ∈ additiveInnerRoom θ₀ α₀ upper := ⟨hqθ, hs⟩
  have V1 : InnerValid θ₀ α₀ upper d r ‖Q‖ q (chargeArguments d q Q 0) := by
    refine ⟨hInRoom, by linarith, by rw [hr]; linarith, ?_⟩
    rw [hzn, div_mul_cancel₀ _ hXpos.ne']
    linarith
  have V2 : InnerValid θ₀ α₀ upper d r R q (chargeArguments d q Q 0) := by
    refine ⟨hInRoom, by linarith, by rw [hr]; linarith, ?_⟩
    rw [hzn]
    have : ‖q‖ / ‖Q‖ * R ≤ 8 * ‖q‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hXpos]
      nlinarith
    linarith
  have h4θR : 4 * L.geometry.threshold < innerOuterModulus L R := by rw [hR0]; linarith
  have hqR0 : ‖q‖ < innerOuterModulus L R := by rw [hR0]; linarith
  have hqmAdm : InnerAdmissible L q (innerModulus L q R) (innerOuterModulus L R) :=
    incrLink_mid_admissible L hthq hqpos h4θR hqR0
  have h4θ1 : 4 * L.geometry.threshold < min (2 * ‖Q‖) (innerOuterModulus L R) :=
    lt_min (by linarith) h4θR
  have hqR1 : ‖q‖ < min (2 * ‖Q‖) (innerOuterModulus L R) := lt_min (by linarith) hqR0
  obtain ⟨q₀, hq0adm⟩ : ∃ q₀, InnerAdmissible L q q₀ (min (2 * ‖Q‖) (innerOuterModulus L R)) :=
    ⟨_, incrLink_mid_admissible L hthq hqpos h4θ1 hqR1⟩
  have hq0a : InnerAdmissible L q q₀ (2 * ‖Q‖) :=
    incrLink_adm_mono hq0adm (min_le_left _ _)
  have hq0b : InnerAdmissible L q q₀ (innerOuterModulus L R) :=
    incrLink_adm_mono hq0adm (min_le_right _ _)
  have hq0θ : L.geometry.threshold < q₀ := hq0a.1
  have h4q0a : 4 * q₀ < 2 * ‖Q‖ := hq0a.2.2.2
  have h4q0b : 4 * q₀ < innerOuterModulus L R := hq0b.2.2.2
  have hqmθ : L.geometry.threshold < innerModulus L q R := hqmAdm.1
  have hqm4 : 4 * innerModulus L q R < innerOuterModulus L R := hqmAdm.2.2.2
  set y := additiveAComplexBoundedCLM C w with hy
  set z := chargeArguments d q Q 0 with hzdef
  set a := innerAmplitudes S q z y with hadef
  set a1 := passageParameters S Q y.1 y.2.1 y.2.2.2 with ha1def
  have hI1 := innerPoint_mem P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper false 0 R ‖Q‖ q₀ (2 * ‖Q‖) q z w
    V1 hw hq0a (Or.inl le_rfl)
  have hI2 := innerPoint_mem P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper false 0 R R q₀ (innerOuterModulus L R) q z w
    V2 hw hq0b (Or.inl hR0.le)
  have hI3 := innerPoint_mem P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper false 0 R R (innerModulus L q R)
    (innerOuterModulus L R) q z w V2 hw hqmAdm (Or.inl hR0.le)
  obtain ⟨hmem1, -, hreh, -, -⟩ := hI1
  obtain ⟨hmem2, -, -, -, -⟩ := hI2
  obtain ⟨hmem3, -, -, -, -⟩ := hI3
  have hz_inner1 : q / 2 ∈ L.geometry.innerRoom upper q₀ (2 * ‖Q‖) := hmem1.1
  have hz_inner2 : q / 2 ∈ L.geometry.innerRoom upper q₀ (innerOuterModulus L R) := hmem2.1
  have haA_box : a ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius L.parameterRadius (2 * ‖Q‖) := hmem1.2.2
  have haB_box : a ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius L.parameterRadius (innerOuterModulus L R) := hmem2.2.2
  have haA_formal : a ∈ radialProfileBox S.slow (complexify S.parameterCenter) A.formal.profileRadius A.formal.parameterRadius (2 * ‖Q‖) := by
    obtain ⟨-, -, -, hwork1, -⟩ := incrPath_geometry P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper ‖Q‖ q₀ (2 * ‖Q‖) q z w V1 hw hq0a (Or.inl le_rfl) (by linarith) (by linarith) (‖q‖ : ℂ) (Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩)
    exact hwork1.1.2.2
  have haB_formal : a ∈ radialProfileBox S.slow (complexify S.parameterCenter) A.formal.profileRadius A.formal.parameterRadius (innerOuterModulus L R) := by
    obtain ⟨-, -, -, hwork2, -⟩ := incrPath_geometry P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper R q₀ (innerOuterModulus L R) q z w V2 hw hq0b (Or.inl hR0.le) (by rw [hR0]; linarith) (by rw [hR0]; linarith) (‖q‖ : ℂ) (Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩)
    exact hwork2.1.2.2
  have hδ : a (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = 2 * y.1 := incrLink_ia_last q z y
  have hpoly_q : q ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt (max ‖q‖ q₀) (2 * ‖Q‖) upper := by
    rw [max_eq_left (by unfold InnerAdmissible at hq0a; linarith)]
    exact incrLink_polygon L.geometry upper hre hα₀.le hα₀t hs hq3
  have hpoly_R : (R : ℂ) ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt (max ‖q‖ q₀) (2 * ‖Q‖) upper := by
    rw [max_eq_left (by unfold InnerAdmissible at hq0a; linarith)]
    exact incrLink_real_polygon L.geometry upper hqR hRhi hRlo hXpos
  have hre_R : 0 < ((R : ℂ)).re := by rw [Complex.ofReal_re]; exact hRpos
  have hz1_inner : q ∈ L.geometry.innerRoom upper ‖q‖ (2 * ‖Q‖) :=
    ⟨incrLink_polygon L.geometry upper hre hα₀.le hα₀t hs hq3, by linarith, by linarith⟩
  have ha1_box : a1 ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius L.parameterRadius (2 * ‖Q‖) :=
    incrLink_a1_box hq0 hQ0 y haA_box
  have hord1 : ∀ i : Fin S.ordinaryDimension,
      a1 (Fin.natAdd (S.slow.count + 1) i) = a (Fin.natAdd (S.slow.count + 1) i) := by
    intro i
    simp [a1, a, passageParameters, innerAmplitudes]
  have hδ1 : y.1 * q = (2 * y.1) * (q / 2) := by ring
  have hcongr1 := slowIncrement_congr L upper hthq (by linarith) hq0θ h4q0a
    hz1_inner hz_inner1 hre hreh ha1_box haA_box
    (incrLink_congr_pos hq0 hQ0 y) (incrLink_congr_neg hq0 y)
    hord1 hδ1 hpoly_q hpoly_R hre hre_R
  obtain ⟨hpq_R0, -⟩ := incrPath_geometry P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper R q₀
    (innerOuterModulus L R) q z w V2 hw hq0b (Or.inl hR0.le) (by rw [hR0]; linarith) (by rw [hR0]; linarith)
    q (Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩)
  obtain ⟨hpq_qm, -⟩ := incrPath_geometry P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper R (innerModulus L q R)
    (innerOuterModulus L R) q z w V2 hw hqmAdm (Or.inl hR0.le) (by rw [hR0]; linarith) (by rw [hR0]; linarith)
    q (Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩)
  obtain ⟨hpR_R0, -⟩ := incrPath_geometry P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper R q₀
    (innerOuterModulus L R) q z w V2 hw hq0b (Or.inl hR0.le) (by rw [hR0]; linarith) (by rw [hR0]; linarith)
    (R : ℂ) (Or.inl ⟨R, left_mem_uIcc, rfl⟩)
  obtain ⟨hpR_qm, -⟩ := incrPath_geometry P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper R (innerModulus L q R)
    (innerOuterModulus L R) q z w V2 hw hqmAdm (Or.inl hR0.le) (by rw [hR0]; linarith) (by rw [hR0]; linarith)
    (R : ℂ) (Or.inl ⟨R, left_mem_uIcc, rfl⟩)
  have hpoly_q2 : q ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt
      (max q₀ (innerModulus L q R)) (innerOuterModulus L R) upper := by
    rcases le_total q₀ (innerModulus L q R) with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hpoly_R2 : (R : ℂ) ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt
      (max q₀ (innerModulus L q R)) (innerOuterModulus L R) upper := by
    rcases le_total q₀ (innerModulus L q R) with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hcongr2 := slowIncrement_congr L upper
    (z₁ := q / 2) (z₂ := q / 2) (δ₁ := 2 * y.1) (δ₂ := 2 * y.1) (a₁ := a) (a₂ := a)
    hq0θ h4q0b hqmθ hqm4
    hz_inner2 hmem3.1 hreh hreh haB_box haB_box
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) rfl
    hpoly_q2 hpoly_R2 hre hre_R
  set F : ℂ → ℂ := fun ζ => canonicalPrimitive L upper q₀ (2 * ‖Q‖) (q / 2, ζ, a) -
      canonicalPrimitive L upper q₀ (innerOuterModulus L R) (q / 2, ζ, a) with hFdef
  have hcancel_q : slowPrimitivePart S (canonicalPrimitive L upper q₀ (2 * ‖Q‖)) (2 * y.1) (q / 2) (q / 2, q, a) -
      slowPrimitivePart S (canonicalPrimitive L upper q₀ (innerOuterModulus L R)) (2 * y.1) (q / 2) (q / 2, q, a) =
      F q := incrLink_action_cancel S _ _ (2 * y.1) (q / 2) q a
  have hcancel_R : slowPrimitivePart S (canonicalPrimitive L upper q₀ (2 * ‖Q‖)) (2 * y.1) (q / 2) (q / 2, (R : ℂ), a) -
      slowPrimitivePart S (canonicalPrimitive L upper q₀ (innerOuterModulus L R)) (2 * y.1) (q / 2) (q / 2, (R : ℂ), a) =
      F (R : ℂ) := incrLink_action_cancel S _ _ (2 * y.1) (q / 2) (R : ℂ) a
  have hdiff_eq : slowChargeIncrement P upper ε R q Q (additiveAComplexBoundedCLM C w) q -
      incrEntry P upper ε R q z (additiveAComplexBoundedCLM C w) = F q - F (R : ℂ) := by
    dsimp only [slowChargeIncrement, incrEntry, incrValue, passagePoint, innerPoint]
    rw [incrLink_norm_eq P ε R hq0 hQ0 y]
    have hcancel_norm : ∀ A B C D N : ℂ, (A - B + N) - (C - D + N) = (A - B) - (C - D) := fun _ _ _ _ _ => by ring
    rw [hcancel_norm, hcongr1, ← hcongr2]
    have hcancel_rearr : ∀ A' B' A'' B'' : ℂ, (A' - B') - (A'' - B'') = (A' - A'') - (B' - B'') := fun _ _ _ _ => by ring
    rw [hcancel_rearr, hcancel_q, hcancel_R]
  set R₁ := min (2 * ‖Q‖) (innerOuterModulus L R) with hR₁def
  set R₂ := max (2 * ‖Q‖) (innerOuterModulus L R) with hR₂def
  have hR₁_left : ∀ h : 2 * ‖Q‖ ≤ innerOuterModulus L R, R₁ = 2 * ‖Q‖ := by
    intro h; rw [hR₁def]; exact min_eq_left h
  have hR₁_right : ∀ h : innerOuterModulus L R ≤ 2 * ‖Q‖, R₁ = innerOuterModulus L R := by
    intro h; rw [hR₁def]; exact min_eq_right h
  have hR₂_left : ∀ h : innerOuterModulus L R ≤ 2 * ‖Q‖, R₂ = 2 * ‖Q‖ := by
    intro h; rw [hR₂def]; exact max_eq_left h
  have hR₂_right : ∀ h : 2 * ‖Q‖ ≤ innerOuterModulus L R, R₂ = innerOuterModulus L R := by
    intro h; rw [hR₂def]; exact max_eq_right h
  have hR₁_le_R₂ : R₁ ≤ R₂ := min_le_max
  have hR₁pos : 0 < R₁ := lt_min (by linarith) (by rw [hR0]; linarith)
  have hR₁1 : 1 ≤ R₁ := by
    refine le_min ?_ ?_
    · linarith [le_max_left (16 * L.geometry.threshold + 32) (4 / p + 1)]
    · rw [hR0]; linarith [le_max_left (16 * L.geometry.threshold + 32) (4 / p + 1)]
  have h4q0_R₁ : 4 * q₀ < R₁ := lt_min h4q0a h4q0b
  have hR₂_16 : R₂ ≤ 16 * R₁ := by
    rcases le_total (2 * ‖Q‖) (innerOuterModulus L R) with h | h
    · rw [hR₁_left h, hR₂_right h, hR0]
      linarith
    · rw [hR₁_right h, hR₂_left h, hR0]
      linarith
  have hR₁_Q4 : ‖Q‖ / 4 ≤ R₁ := by
    rcases le_total (2 * ‖Q‖) (innerOuterModulus L R) with h | h
    · rw [hR₁_left h]; linarith
    · rw [hR₁_right h, hR0]; linarith
  have hz_inner_R₁ : q / 2 ∈ L.geometry.innerRoom upper q₀ R₁ := by
    rcases le_total (2 * ‖Q‖) (innerOuterModulus L R) with h | h
    · rw [hR₁_left h]; exact hz_inner1
    · rw [hR₁_right h]; exact hz_inner2
  have ha_box_R₂ : a ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius L.parameterRadius R₂ := by
    rcases le_total (2 * ‖Q‖) (innerOuterModulus L R) with h | h
    · rw [hR₂_right h]; exact haB_box
    · rw [hR₂_left h]; exact haA_box
  have hgw_bound : ∀ w : ℂ, w ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt q₀ R₁ upper →
      0 < w.re → ‖w‖ ≤ R₁ →
      ‖L.entry .slope upper q₀ (2 * ‖Q‖) (q / 2, w, a) - L.entry .slope upper q₀ (innerOuterModulus L R) (q / 2, w, a)‖ ≤
        C_slope * Kn * M_gw * Real.exp (- (c_gw / 4) * R₁) := by
    intro w hw hre_w hwnorm
    have hgw := hanchor upper q₀ R₁ R₂ (q / 2) w a hq0θ h4q0_R₁ hR₁_le_R₂ hR₂_16 hz_inner_R₁ hw hre_w hwnorm ha_box_R₂
    have hdiff_le : ‖L.entry .slope upper q₀ R₁ (q / 2, w, a) - L.entry .slope upper q₀ R₂ (q / 2, w, a)‖ ≤
        C_slope * (Kn * (1 + R₁) ^ P_gw * Real.exp (-c_gw * R₁)) :=
      incrLink_slope_diff_le L upper hq0θ h4q0_R₁ hR₁_le_R₂ hz_inner_R₁ hw ha_box_R₂ Kn c_gw P_gw hgw
    have hsymm : ‖L.entry .slope upper q₀ (2 * ‖Q‖) (q / 2, w, a) - L.entry .slope upper q₀ (innerOuterModulus L R) (q / 2, w, a)‖ =
        ‖L.entry .slope upper q₀ R₁ (q / 2, w, a) - L.entry .slope upper q₀ R₂ (q / 2, w, a)‖ := by
      rcases le_total (2 * ‖Q‖) (innerOuterModulus L R) with h | h
      · rw [hR₁_left h, hR₂_right h]
      · rw [hR₁_right h, hR₂_left h, norm_sub_rev]
    rw [hsymm]
    have hpoly_exp := incrLink_poly_exp (c_gw / 2) P_gw (by linarith) (by linarith : 0 ≤ R₁)
    have hdec : (1 + R₁) ^ P_gw * Real.exp (-c_gw * R₁) ≤ M_gw * Real.exp (- (c_gw / 4) * R₁) := by
      have e : -c_gw * R₁ = - (c_gw / 2) * R₁ + - (c_gw / 2) * R₁ := by ring
      rw [e, Real.exp_add]
      have hM_eq : (2 / (c_gw / 2)) ^ ⌈P_gw⌉₊ * ((⌈P_gw⌉₊).factorial : ℝ) * Real.exp ((c_gw / 2) / 2) = M_gw := by
        dsimp [M_gw]
        have : 2 / (c_gw / 2) = 4 / c_gw := by ring
        have : (c_gw / 2) / 2 = c_gw / 4 := by ring
        rw [‹2 / (c_gw / 2) = 4 / c_gw›, ‹(c_gw / 2) / 2 = c_gw / 4›]
      have hE_eq : - ((c_gw / 2) / 2) * R₁ = - (c_gw / 4) * R₁ := by ring
      rw [hM_eq, hE_eq] at hpoly_exp
      calc (1 + R₁) ^ P_gw * (Real.exp (- (c_gw / 2) * R₁) * Real.exp (- (c_gw / 2) * R₁))
          = ((1 + R₁) ^ P_gw * Real.exp (- (c_gw / 2) * R₁)) * Real.exp (- (c_gw / 2) * R₁) := by ring
        _ ≤ (M_gw * Real.exp (- (c_gw / 4) * R₁)) * Real.exp (- (c_gw / 2) * R₁) := by
          apply mul_le_mul_of_nonneg_right hpoly_exp (Real.exp_nonneg _)
        _ ≤ (M_gw * Real.exp (- (c_gw / 4) * R₁)) * 1 := by
          have h1 : Real.exp (- (c_gw / 2) * R₁) ≤ 1 := by
            rw [← Real.exp_zero]
            apply Real.exp_le_exp.mpr
            have : 0 ≤ (c_gw / 2) * R₁ := by positivity
            linarith
          apply mul_le_mul_of_nonneg_left h1
          positivity
        _ = M_gw * Real.exp (- (c_gw / 4) * R₁) := mul_one _
    calc ‖L.entry .slope upper q₀ R₁ (q / 2, w, a) - L.entry .slope upper q₀ R₂ (q / 2, w, a)‖
        ≤ C_slope * (Kn * (1 + R₁) ^ P_gw * Real.exp (-c_gw * R₁)) := hdiff_le
      _ = C_slope * Kn * ((1 + R₁) ^ P_gw * Real.exp (-c_gw * R₁)) := by ring
      _ ≤ C_slope * Kn * (M_gw * Real.exp (- (c_gw / 4) * R₁)) := by
        apply mul_le_mul_of_nonneg_left hdec
        positivity
      _ = C_slope * Kn * M_gw * Real.exp (- (c_gw / 4) * R₁) := by ring
  have hseg1_bound : ‖F q - F (‖q‖ : ℂ)‖ ≤ 4 * C_slope * Kn * M_gw * Real.exp (- (c_gw / 4) * R₁) := by
    have hpath : ∀ t ∈ Icc (0 : ℝ) 1,
        let ζ := (‖q‖ : ℂ) + (t : ℂ) * (q - ‖q‖)
        (q / 2, ζ, a) ∈ lateralPolygonDomain L upper q₀ (2 * ‖Q‖) ∧
        (q / 2, ζ, a) ∈ lateralPolygonDomain L upper q₀ (innerOuterModulus L R) ∧
        0 < ζ.re ∧ ‖q‖ / 2 ≤ ‖ζ‖ := by
      intro t ht
      obtain ⟨hp1, hre1, hn1, -⟩ := incrPath_geometry P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper ‖Q‖ q₀ (2 * ‖Q‖) q z w V1 hw hq0a (Or.inl le_rfl) (by linarith) (by linarith) _ (Or.inr ⟨t, ht, rfl⟩)
      obtain ⟨hp2, hre2, hn2, -⟩ := incrPath_geometry P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper R q₀ (innerOuterModulus L R) q z w V2 hw hq0b (Or.inl hR0.le) (by rw [hR0]; linarith) (by rw [hR0]; linarith) _ (Or.inr ⟨t, ht, rfl⟩)
      exact ⟨⟨hz_inner1, hp1, haA_box⟩, ⟨hz_inner2, hp2, haB_box⟩, hre1, hn1⟩
    have hbd : ∀ t ∈ Icc (0 : ℝ) 1,
        let ζ := (‖q‖ : ℂ) + (t : ℂ) * (q - ‖q‖)
        ‖L.entry .slope upper q₀ (2 * ‖Q‖) (q / 2, ζ, a) - L.entry .slope upper q₀ (innerOuterModulus L R) (q / 2, ζ, a)‖ ≤
          C_slope * Kn * M_gw * Real.exp (- (c_gw / 4) * R₁) := by
      intro t ht
      set ζ := (‖q‖ : ℂ) + (t : ℂ) * (q - ‖q‖) with hζdef
      obtain ⟨hp1, hre1, -, -⟩ := incrPath_geometry P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper ‖Q‖ q₀ (2 * ‖Q‖) q z w V1 hw hq0a (Or.inl le_rfl) (by linarith) (by linarith) ζ (Or.inr ⟨t, ht, rfl⟩)
      obtain ⟨hp2, -, -, -⟩ := incrPath_geometry P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper R q₀ (innerOuterModulus L R) q z w V2 hw hq0b (Or.inl hR0.le) (by rw [hR0]; linarith) (by rw [hR0]; linarith) ζ (Or.inr ⟨t, ht, rfl⟩)
      have hpR₁ : ζ ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt q₀ R₁ upper := by
        rcases le_total (2 * ‖Q‖) (innerOuterModulus L R) with h | h
        · rwa [hR₁_left h]
        · rwa [hR₁_right h]
      have hζnorm : ‖ζ‖ ≤ R₁ := by
        have hζ_eq : ζ = (1 - (t : ℂ)) * (‖q‖ : ℂ) + (t : ℂ) * q := by
          dsimp [ζ]
          ring
        rw [hζ_eq]
        calc ‖(1 - (t : ℂ)) * (‖q‖ : ℂ) + (t : ℂ) * q‖
            ≤ ‖(1 - (t : ℂ)) * (‖q‖ : ℂ)‖ + ‖(t : ℂ) * q‖ := norm_add_le _ _
          _ = (1 - t) * ‖q‖ + t * ‖q‖ := by
            rw [norm_mul, norm_mul]
            have h1 : ‖1 - (t : ℂ)‖ = 1 - t := by
              have : 1 - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; rfl
              rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])]
            have h2 : ‖(t : ℂ)‖ = t := by
              rw [Complex.norm_real, Real.norm_of_nonneg ht.1]
            have h3 : ‖(‖q‖ : ℂ)‖ = ‖q‖ := by
              rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
            rw [h1, h2, h3]
          _ = ‖q‖ := by ring
          _ ≤ R₁ := hqR1.le
      exact hgw_bound ζ hpR₁ hre1 hζnorm
    have hseg1 := incrLink_segment1 L upper hq0θ h4q0a h4q0b (2 * y.1) q a hδ hqpos hpath _ (by positivity) hbd
    calc ‖F q - F (‖q‖ : ℂ)‖ ≤ 4 * (C_slope * Kn * M_gw * Real.exp (- (c_gw / 4) * R₁)) := hseg1
      _ = 4 * C_slope * Kn * M_gw * Real.exp (- (c_gw / 4) * R₁) := by ring
  have hseg2a_bound : ‖F ↑(min R R₁) - F ↑‖q‖‖ ≤ C_slope * Kn * M_gw * M_lin * Real.exp (- (c_gw / 8) * R₁) := by
    set a₀ := min ‖q‖ (min R R₁) with ha₀def
    set b₀ := max ‖q‖ (min R R₁) with hb₀def
    have ha₀_le_b₀ : a₀ ≤ b₀ := min_le_max
    have ha₀1 : 1 ≤ a₀ := le_min h1q (le_min h1R hR₁1)
    have hb₀_le_R₁ : b₀ ≤ R₁ := max_le hqR1.le (min_le_right _ _)
    have hpath : ∀ s ∈ Icc a₀ b₀,
        (q / 2, (s : ℂ), a) ∈ lateralPolygonDomain L upper q₀ (2 * ‖Q‖) ∧
        (q / 2, (s : ℂ), a) ∈ lateralPolygonDomain L upper q₀ (innerOuterModulus L R) := by
      intro s hs
      have hs_uIcc : s ∈ Set.uIcc R ‖q‖ := incrLink_uIcc_subset ‖q‖ R R₁ (norm_nonneg q) hqR1 hs
      obtain ⟨hp2, -, -, -⟩ := incrPath_geometry P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper R q₀ (innerOuterModulus L R) q z w V2 hw hq0b (Or.inl hR0.le) (by rw [hR0]; linarith) (by rw [hR0]; linarith) (s : ℂ) (Or.inl ⟨s, hs_uIcc, rfl⟩)
      have hs_pos : 0 < s := by linarith [hs.1, ha₀1]
      have hs_le_Q : s ≤ 2 * ‖Q‖ := by
        calc s ≤ b₀ := hs.2
          _ ≤ R₁ := hb₀_le_R₁
          _ ≤ 2 * ‖Q‖ := min_le_left _ _
      have hp1 := incrLink_real_polygon_of_mem L.geometry upper (by linarith [L.geometry.factor_large]) (by linarith [L.geometry.slope_large]) hs_pos hs_le_Q (by linarith [hXpos]) hp2
      exact ⟨⟨hz_inner1, hp1, haA_box⟩, ⟨hz_inner2, hp2, haB_box⟩⟩
    have hbd : ∀ s ∈ Icc a₀ b₀,
        ‖L.entry .slope upper q₀ (2 * ‖Q‖) (q / 2, (s : ℂ), a) - L.entry .slope upper q₀ (innerOuterModulus L R) (q / 2, (s : ℂ), a)‖ ≤
          C_slope * Kn * M_gw * Real.exp (- (c_gw / 4) * R₁) := by
      intro s hs
      have hs_uIcc : s ∈ Set.uIcc R ‖q‖ := incrLink_uIcc_subset ‖q‖ R R₁ (norm_nonneg q) hqR1 hs
      obtain ⟨hp2, hre2, -, -⟩ := incrPath_geometry P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper R q₀ (innerOuterModulus L R) q z w V2 hw hq0b (Or.inl hR0.le) (by rw [hR0]; linarith) (by rw [hR0]; linarith) (s : ℂ) (Or.inl ⟨s, hs_uIcc, rfl⟩)
      have hs_pos : 0 < s := by linarith [hs.1, ha₀1]
      have hs_le_R₁ : s ≤ R₁ := le_trans hs.2 hb₀_le_R₁
      have hpR₁ := incrLink_real_polygon_of_mem L.geometry upper (by linarith [L.geometry.factor_large]) (by linarith [L.geometry.slope_large]) hs_pos hs_le_R₁ hR₁pos hp2
      have hnorm_s : ‖(s : ℂ)‖ ≤ R₁ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
        exact hs_le_R₁
      exact hgw_bound (s : ℂ) hpR₁ hre2 hnorm_s
    have hseg2a := incrLink_segment2a L upper hq0θ h4q0a h4q0b (2 * y.1) q a hδ ha₀1 ha₀_le_b₀ hb₀_le_R₁ hpath _ (by positivity) hbd
    have hsymm : ‖F ↑(min R R₁) - F ↑‖q‖‖ = ‖(F (b₀ : ℂ) - F (a₀ : ℂ))‖ := by
      rcases le_total ‖q‖ (min R R₁) with h | h
      · have ha₀ : a₀ = ‖q‖ := by rw [ha₀def]; exact min_eq_left h
        have hb₀ : b₀ = min R R₁ := by rw [hb₀def]; exact max_eq_right h
        rw [ha₀, hb₀]
      · have ha₀ : a₀ = min R R₁ := by rw [ha₀def]; exact min_eq_right h
        have hb₀ : b₀ = ‖q‖ := by rw [hb₀def]; exact max_eq_left h
        rw [ha₀, hb₀]
        exact norm_sub_rev _ _
    rw [hsymm]
    have hR₁_exp : R₁ * Real.exp (- (c_gw / 4) * R₁) ≤ M_lin * Real.exp (- (c_gw / 8) * R₁) := by
      have h := incrLink_lin_exp (c_gw / 4) (by linarith) (by linarith : 0 ≤ R₁)
      have heq : (2 / (c_gw / 4)) * Real.exp ((c_gw / 4) / 2) * Real.exp (-((c_gw / 4) / 2) * R₁) =
          M_lin * Real.exp (- (c_gw / 8) * R₁) := by
        dsimp [M_lin]
        ring_nf
      rwa [heq] at h
    calc ‖F (b₀ : ℂ) - F (a₀ : ℂ)‖
        ≤ C_slope * Kn * M_gw * Real.exp (- (c_gw / 4) * R₁) * R₁ := hseg2a
      _ = C_slope * Kn * M_gw * (R₁ * Real.exp (- (c_gw / 4) * R₁)) := by ring
      _ ≤ C_slope * Kn * M_gw * (M_lin * Real.exp (- (c_gw / 8) * R₁)) := by
        apply mul_le_mul_of_nonneg_left hR₁_exp
        positivity
      _ = C_slope * Kn * M_gw * M_lin * Real.exp (- (c_gw / 8) * R₁) := by ring
  have hfinal : ‖F q - F (R : ℂ)‖ ≤ constant * Real.exp (-(decay * ‖Q‖)) := by
    have hQ_decay1 : Real.exp (- (c_gw / 4) * R₁) ≤ Real.exp (- (decay * ‖Q‖)) := by
      apply Real.exp_le_exp.mpr
      have h1 : decay * ‖Q‖ ≤ (c_gw / 32) * ‖Q‖ := mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
      have h2 : (c_gw / 32) * ‖Q‖ ≤ (c_gw / 4) * R₁ := by
        calc (c_gw / 32) * ‖Q‖ = (c_gw / 8) * (‖Q‖ / 4) := by ring
          _ ≤ (c_gw / 8) * R₁ := mul_le_mul_of_nonneg_left hR₁_Q4 (by positivity)
          _ ≤ (c_gw / 4) * R₁ := by
            have : c_gw / 8 ≤ c_gw / 4 := by linarith [hc_gw]
            exact mul_le_mul_of_nonneg_right this (by positivity)
      linarith
    have hQ_decay2 : Real.exp (- (c_gw / 8) * R₁) ≤ Real.exp (- (decay * ‖Q‖)) := by
      apply Real.exp_le_exp.mpr
      have h1 : decay * ‖Q‖ ≤ (c_gw / 32) * ‖Q‖ := mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
      have h2 : (c_gw / 32) * ‖Q‖ ≤ (c_gw / 8) * R₁ := by
        calc (c_gw / 32) * ‖Q‖ = (c_gw / 8) * (‖Q‖ / 4) := by ring
          _ ≤ (c_gw / 8) * R₁ := mul_le_mul_of_nonneg_left hR₁_Q4 (by positivity)
      linarith
    by_cases hR_case : R₁ < R
    · -- Case 1: R₁ < R
      have hR₁_eq : R₁ = 2 * ‖Q‖ := by
        have hmin : R₁ = min (2 * ‖Q‖) (2 * R) := by rw [hR₁def, hR0]
        rcases le_total (2 * ‖Q‖) (2 * R) with h | h
        · rw [hmin, min_eq_left h]
        · rw [hmin, min_eq_right h] at hR_case
          linarith [hRpos]
      have hmin_eq : min R R₁ = R₁ := min_eq_right hR_case.le
      have h1_le_R₁ : 1 ≤ R₁ := hR₁1
      have hJ1 : 1 ≤ ⌊p * R₁⌋₊ := by
        have hpR₁ : 1 ≤ p * R₁ := by
          have h1 : 4 / p < ‖Q‖ := by linarith
          have hdiv : 4 / p = 4 * (1 / p) := by ring
          rw [hdiv] at h1
          have h2 : 1 / p < ‖Q‖ / 4 := by linarith
          have h3 : 1 / p ≤ R₁ := h2.le.trans hR₁_Q4
          have := (div_le_iff₀ hp).mp h3
          rwa [mul_comm] at this
        exact Nat.le_floor (by exact_mod_cast hpR₁)
      have hR_le_4A : R ≤ 4 * (2 * ‖Q‖) := by linarith
      have hR_le_4B : R ≤ 4 * (innerOuterModulus L R) := by rw [hR0]; linarith
      have hseg2b := incrLink_segment2b L (A := A) upper hq0θ h4q0a h4q0b (2 * y.1) q a hδ hreh
        h1_le_R₁ hR_case.le h4q0_R₁ hR_le_4A hR_le_4B
        ⟨hz_inner1, hz_inner2⟩ haA_box haB_box haA_formal haB_formal
        K_rem c_rem p hK_rem hp hpK hpc hrem hJ1
      have hhalf_bound := incrLink_pow_half_le p R₁ hp (by
        have h1 : 4 / p < ‖Q‖ := by linarith
        have hdiv : 4 / p = 4 * (1 / p) := by ring
        rw [hdiv] at h1
        have h2 : 1 / p < ‖Q‖ / 4 := by linarith
        exact h2.le.trans hR₁_Q4)
      have hR₁_rem_exp : R₁ * Real.exp (- d_rem * R₁) ≤ M_rem * Real.exp (- (d_rem / 2) * R₁) := by
        have hlin := incrLink_lin_exp (d_rem / 2) (by linarith) (by linarith : 0 ≤ R₁)
        have heq : - d_rem * R₁ = - (d_rem / 2) * R₁ + - (d_rem / 2) * R₁ := by ring
        rw [heq, Real.exp_add]
        calc R₁ * (Real.exp (- (d_rem / 2) * R₁) * Real.exp (- (d_rem / 2) * R₁))
            = (R₁ * Real.exp (- (d_rem / 2) * R₁)) * Real.exp (- (d_rem / 2) * R₁) := by ring
          _ ≤ ((2 / (d_rem / 2)) * Real.exp ((d_rem / 2) / 2) * Real.exp (- ((d_rem / 2) / 2) * R₁)) * Real.exp (- (d_rem / 2) * R₁) := by
            apply mul_le_mul_of_nonneg_right hlin (Real.exp_nonneg _)
          _ = (M_rem * Real.exp (- (d_rem / 4) * R₁)) * Real.exp (- (d_rem / 2) * R₁) := by
            have hM : (2 / (d_rem / 2)) * Real.exp ((d_rem / 2) / 2) = M_rem := by dsimp [M_rem]; ring_nf
            have hE : - ((d_rem / 2) / 2) * R₁ = - (d_rem / 4) * R₁ := by ring
            rw [hM, hE]
          _ ≤ (M_rem * 1) * Real.exp (- (d_rem / 2) * R₁) := by
            have h1 : Real.exp (- (d_rem / 4) * R₁) ≤ 1 := by
              rw [← Real.exp_zero]
              apply Real.exp_le_exp.mpr
              have : 0 ≤ (d_rem / 4) * R₁ := by positivity
              linarith
            gcongr
          _ = M_rem * Real.exp (- (d_rem / 2) * R₁) := by ring
      have h2b_final : ‖F (R : ℂ) - F (R₁ : ℂ)‖ ≤ 128 * K_rem * M_rem * Real.exp (- (d_rem / 2) * R₁) := by
        calc ‖F (R : ℂ) - F (R₁ : ℂ)‖
            ≤ (2 * K_rem * (1 / 2) ^ ⌊p * R₁⌋₊) * (R - R₁) := hseg2b
          _ ≤ (2 * K_rem * (2 * Real.exp (- d_rem * R₁))) * (R - R₁) := by
            apply mul_le_mul_of_nonneg_right _ (by linarith)
            apply mul_le_mul_of_nonneg_left hhalf_bound (by positivity)
          _ = (4 * K_rem * Real.exp (- d_rem * R₁)) * (R - R₁) := by ring
          _ ≤ (4 * K_rem * Real.exp (- d_rem * R₁)) * (32 * R₁) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have : R ≤ 32 * R₁ := by
              rw [hR₁_eq]
              linarith
            linarith
          _ = 128 * K_rem * (R₁ * Real.exp (- d_rem * R₁)) := by ring
          _ ≤ 128 * K_rem * (M_rem * Real.exp (- (d_rem / 2) * R₁)) :=
            mul_le_mul_of_nonneg_left hR₁_rem_exp (by positivity)
          _ = 128 * K_rem * M_rem * Real.exp (- (d_rem / 2) * R₁) := by ring
      have hQ_decay3 : Real.exp (- (d_rem / 2) * R₁) ≤ Real.exp (- (decay * ‖Q‖)) := by
        apply Real.exp_le_exp.mpr
        have h1 : decay * ‖Q‖ ≤ (d_rem / 8) * ‖Q‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
        have h2 : (d_rem / 8) * ‖Q‖ ≤ (d_rem / 2) * R₁ := by
          calc (d_rem / 8) * ‖Q‖ = (d_rem / 2) * (‖Q‖ / 4) := by ring
            _ ≤ (d_rem / 2) * R₁ := mul_le_mul_of_nonneg_left hR₁_Q4 (by positivity)
        linarith
      have hdecomp : F q - F (R : ℂ) = (F q - F (‖q‖ : ℂ)) - (F (R₁ : ℂ) - F (‖q‖ : ℂ)) - (F (R : ℂ) - F (R₁ : ℂ)) := by ring
      rw [hdecomp]
      calc ‖(F q - F (‖q‖ : ℂ)) - (F (R₁ : ℂ) - F (‖q‖ : ℂ)) - (F (R : ℂ) - F (R₁ : ℂ))‖
          ≤ ‖(F q - F (‖q‖ : ℂ)) - (F (R₁ : ℂ) - F (‖q‖ : ℂ))‖ + ‖F (R : ℂ) - F (R₁ : ℂ)‖ := norm_sub_le _ _
        _ ≤ ‖F q - F (‖q‖ : ℂ)‖ + ‖F (R₁ : ℂ) - F (‖q‖ : ℂ)‖ + ‖F (R : ℂ) - F (R₁ : ℂ)‖ := by
          linarith [norm_sub_le (F q - F (‖q‖ : ℂ)) (F (R₁ : ℂ) - F (‖q‖ : ℂ))]
        _ ≤ (4 * C_slope * Kn * M_gw * Real.exp (- (c_gw / 4) * R₁)) +
            (C_slope * Kn * M_gw * M_lin * Real.exp (- (c_gw / 8) * R₁)) +
            (128 * K_rem * M_rem * Real.exp (- (d_rem / 2) * R₁)) := by
          rw [hmin_eq] at hseg2a_bound
          linarith [hseg1_bound, hseg2a_bound, h2b_final]
        _ ≤ (4 * C_slope * Kn * M_gw * Real.exp (- (decay * ‖Q‖))) +
            (C_slope * Kn * M_gw * M_lin * Real.exp (- (decay * ‖Q‖))) +
            (128 * K_rem * M_rem * Real.exp (- (decay * ‖Q‖))) := by
          gcongr
        _ = constant * Real.exp (- (decay * ‖Q‖)) := by
          simp only [constant]; ring
    · -- Case 2: R ≤ R₁
      have hmin_eq : min R R₁ = R := min_eq_left (not_lt.mp hR_case)
      have hdecomp : F q - F (R : ℂ) = (F q - F (‖q‖ : ℂ)) - (F (R : ℂ) - F (‖q‖ : ℂ)) := by ring
      rw [hdecomp]
      calc ‖(F q - F (‖q‖ : ℂ)) - (F (R : ℂ) - F (‖q‖ : ℂ))‖
          ≤ ‖F q - F (‖q‖ : ℂ)‖ + ‖F (R : ℂ) - F (‖q‖ : ℂ)‖ := norm_sub_le _ _
        _ ≤ (4 * C_slope * Kn * M_gw * Real.exp (- (c_gw / 4) * R₁)) +
            (C_slope * Kn * M_gw * M_lin * Real.exp (- (c_gw / 8) * R₁)) := by
          rw [hmin_eq] at hseg2a_bound
          linarith [hseg1_bound, hseg2a_bound]
        _ ≤ (4 * C_slope * Kn * M_gw * Real.exp (- (decay * ‖Q‖))) +
            (C_slope * Kn * M_gw * M_lin * Real.exp (- (decay * ‖Q‖))) := by
          gcongr
        _ ≤ constant * Real.exp (- (decay * ‖Q‖)) := by
          simp only [constant]
          have : 0 ≤ 128 * K_rem * M_rem * Real.exp (- (decay * ‖Q‖)) := by positivity
          linarith
  rw [hdiff_eq]
  exact hfinal

end Hilbert16.AdditiveA
