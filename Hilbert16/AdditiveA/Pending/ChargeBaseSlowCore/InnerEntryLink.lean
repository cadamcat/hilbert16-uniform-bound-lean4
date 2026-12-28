import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerAnchorLateral
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerCongr
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerPointMem
import Hilbert16.AdditiveA.Pending.ParametersBox
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveExtendedPolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # The inner entries and the actual entries at the inner endpoint -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The numerator of `e D`, for a rational `e ≥ 0` whose denominator divides `D`, is the natural number `e D`. -/
lemma innerEntryLink_natCast_mul (e : ℚ) (D : ℕ) (hD : e.den ∣ D) (he : 0 ≤ e) :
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

/-- The charge arguments: `z = (q/Q)^{1/d}` written through the principal logarithms. -/
lemma innerEntryLink_chargeArguments {q Q : ℂ} (d : ℕ) (hq : q ≠ 0) (hQ : Q ≠ 0) :
    chargeArguments d q Q 0 = Complex.exp (Complex.log q / d - Complex.log Q / d) := by
  show chargePower d 1 q * chargePower d (-1) Q = _
  unfold chargePower
  rw [Complex.cpow_def_of_ne_zero hq, Complex.cpow_def_of_ne_zero hQ, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The `d`-th power of the charge argument `z` is the ratio `q / Q`. -/
lemma innerEntryLink_chargeArguments_pow {q Q : ℂ} {d : ℕ} (hd : (d : ℂ) ≠ 0) (hq : q ≠ 0) (hQ : Q ≠ 0) :
    chargeArguments d q Q 0 ^ d = q / Q := by
  rw [innerEntryLink_chargeArguments d hq hQ, ← Complex.exp_nat_mul]
  have h : (d : ℂ) * (Complex.log q / d - Complex.log Q / d) = Complex.log q - Complex.log Q := by
    field_simp
  rw [h, Complex.exp_sub, Complex.exp_log hq, Complex.exp_log hQ]

/-- A positive slow amplitude: `z^n exp(-e log q) = exp(-e log Q)` when `n = e d`. -/
lemma innerEntryLink_amp {q Q : ℂ} {d : ℕ} (hd : (d : ℂ) ≠ 0) (hq : q ≠ 0) (hQ : Q ≠ 0) (e : ℚ) (n : ℕ)
    (hn : (n : ℂ) = (e : ℂ) * (d : ℂ)) :
    chargeArguments d q Q 0 ^ n * Complex.exp (-(e : ℂ) * Complex.log q) =
      Complex.exp (-(e : ℂ) * Complex.log Q) := by
  rw [innerEntryLink_chargeArguments d hq hQ, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  rw [hn]
  field_simp
  ring

/-- Splitting the logarithm of `q` as `log 2 + log (q/2)`. -/
lemma innerEntryLink_exp_split {q : ℂ} (hq : q ≠ 0) (e : ℚ) :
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

/-- The exponential factor `exp(-e log 2)` is at least one for a negative exponent. -/
lemma innerEntryLink_one_le_norm_exp_log_two {e : ℚ} (he : e < 0) :
    1 ≤ ‖Complex.exp (-(e : ℂ) * Complex.log 2)‖ := by
  rw [Complex.norm_exp]
  apply Real.one_le_exp
  have he' : (e : ℝ) < 0 := by exact_mod_cast he
  have hre : (-(e : ℂ) * Complex.log 2).re = -(e : ℝ) * Real.log 2 := by
    simp [Complex.log_re]
  rw [hre]
  exact mul_nonneg (by linarith) (Real.log_nonneg (by norm_num))

/-- The positive amplitude exponent: `N = e d` as a natural number cast to `ℂ`. -/
lemma innerEntryLink_pos_cast (S : AdditiveASpec) (j : Fin S.slow.count) (he : 0 ≤ S.slow.exponent j) :
    ((innerPositivePower S j : ℕ) : ℂ) = (S.slow.exponent j : ℂ) * ((additiveASlowDenominator S : ℕ) : ℂ) := by
  unfold innerPositivePower
  exact innerEntryLink_natCast_mul _ _ (additiveASlowDenominator_dvd S j) he

/-- The passage parameters at a slow index. -/
lemma innerEntryLink_pp_castSucc {S : AdditiveASpec} (Q δ : ℂ) (χ : ComplexSpace S.slow.count)
    (η : ComplexSpace S.ordinaryDimension) (j : Fin S.slow.count) :
    passageParameters S Q δ χ η (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) =
      χ j * (if S.slow.exponent j < 0 then 1 else Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log Q)) := by
  rw [passageParameters, Fin.append_left]
  exact Fin.append_left _ _ j

/-- The passage parameters at the logarithmic correction slot. -/
lemma innerEntryLink_pp_last {S : AdditiveASpec} (Q δ : ℂ) (χ : ComplexSpace S.slow.count)
    (η : ComplexSpace S.ordinaryDimension) :
    passageParameters S Q δ χ η (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = δ := by
  rw [passageParameters, Fin.append_left]
  exact Fin.append_right _ _ 0

/-- The inner amplitudes at a slow index. -/
lemma innerEntryLink_ia_castSucc {S : AdditiveASpec} (q z : ℂ) (y : AdditiveABoundedPoint S)
    (j : Fin S.slow.count) :
    innerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) =
      y.2.1 j * (if S.slow.exponent j < 0 then Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log 2)
        else z ^ innerPositivePower S j * Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q)) := by
  rw [innerAmplitudes, Fin.append_left]
  exact Fin.append_left _ _ j

/-- The inner amplitudes at the logarithmic correction slot. -/
lemma innerEntryLink_ia_last {S : AdditiveASpec} (q z : ℂ) (y : AdditiveABoundedPoint S) :
    innerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = 2 * y.1 := by
  rw [innerAmplitudes, Fin.append_left]
  exact Fin.append_right _ _ 0

lemma innerEntryLink_weight_castSucc (T : SlowProfileList) (j : Fin T.count) :
    additiveSlowWeight T (Fin.castSucc j) = T.exponent j := by
  rw [additiveSlowWeight]
  exact Fin.append_left _ _ j

lemma innerEntryLink_weight_last (T : SlowProfileList) :
    additiveSlowWeight T (Fin.last T.count) = -1 := by
  rw [additiveSlowWeight]
  exact Fin.append_right _ _ 0

/-- At a nonnegative slow exponent, the passage point and the inner point have the same amplitude. -/
lemma innerEntryLink_amp_eq {S : AdditiveASpec} {q Q z : ℂ} {d : ℕ} (hd : (d : ℂ) ≠ 0) (hq : q ≠ 0)
    (hQ : Q ≠ 0) (hz : z = chargeArguments d q Q 0) (y : AdditiveABoundedPoint S) (j : Fin S.slow.count)
    (he : 0 ≤ S.slow.exponent j)
    (hcast : ((innerPositivePower S j : ℕ) : ℂ) = (S.slow.exponent j : ℂ) * (d : ℂ)) :
    (passagePoint S (q, Q, y) q).2.2 (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) =
      (innerPoint S q z y).2.2 (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) := by
  subst hz
  show passageParameters S Q y.1 y.2.1 y.2.2.2 (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) =
    innerAmplitudes S q (chargeArguments d q Q 0) y (Fin.castAdd S.ordinaryDimension (Fin.castSucc j))
  rw [innerEntryLink_pp_castSucc, innerEntryLink_ia_castSucc, if_neg (not_lt.mpr he),
    if_neg (not_lt.mpr he)]
  rw [← innerEntryLink_amp hd hq hQ (S.slow.exponent j) (innerPositivePower S j) hcast]

/-- Admissible inner moduli exist between the inner clock and any larger outer modulus. -/
lemma innerEntryLink_mid_admissible {S : AdditiveASpec} (L : AdditiveALateralLinearization S) {q : ℂ}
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

/-- Admissibility passes to a larger outer modulus. -/
lemma innerEntryLink_adm_mono {S : AdditiveASpec} {L : AdditiveALateralLinearization S} {q : ℂ}
    {q₀ R₁ R₀ : ℝ} (h : InnerAdmissible L q q₀ R₁) (hR : R₁ ≤ R₀) : InnerAdmissible L q q₀ R₀ := by
  unfold InnerAdmissible at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, lt_of_lt_of_le h.2.2.2 hR⟩

/-- The polygon of one lateral construction contains the point `q` at the frozen modulus `‖q‖`. -/
lemma innerEntryLink_polygon (G : AdditiveLateralGeometry) (upper : Bool) {q : ℂ} {α X : ℝ}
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

/-- The polynomial factor is dominated by an exponential loss. -/
lemma innerEntryLink_poly_exp (c P : ℝ) (hc : 0 < c) {A : ℝ} (hA : 0 ≤ A) :
    (1 + A) ^ P * Real.exp (-c * A) ≤
      (2 / c) ^ ⌈P⌉₊ * ((⌈P⌉₊).factorial : ℝ) * Real.exp (c / 2) * Real.exp (-(c / 2) * A) := by
  have hc0 : c ≠ 0 := hc.ne'
  have hPN : P ≤ ((⌈P⌉₊ : ℕ) : ℝ) := Nat.le_ceil P
  have h1 : (1 + A) ^ P ≤ (1 + A) ^ ((⌈P⌉₊ : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hPN
  have h1' : (1 + A) ^ ((⌈P⌉₊ : ℕ) : ℝ) = (1 + A) ^ ⌈P⌉₊ := Real.rpow_natCast _ _
  have hu : 0 ≤ c / 2 * (1 + A) := by
    have : 0 ≤ c / 2 := by linarith
    exact mul_nonneg this (by linarith)
  have h2 := Real.pow_div_factorial_le_exp _ hu ⌈P⌉₊
  have hf : (0:ℝ) < ((⌈P⌉₊).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hexp : Real.exp (c / 2 * (1 + A)) = Real.exp (c / 2) * Real.exp ((c / 2) * A) := by
    rw [← Real.exp_add]
    ring_nf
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
    rw [← Real.exp_add]
    ring_nf
  calc (1 + A) ^ P * Real.exp (-c * A) ≤ (1 + A) ^ ⌈P⌉₊ * Real.exp (-c * A) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        linarith [h1, h1']
    _ ≤ (2 / c) ^ ⌈P⌉₊ * (((⌈P⌉₊).factorial : ℝ) * (Real.exp (c / 2) * Real.exp ((c / 2) * A))) *
          Real.exp (-c * A) := mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg _)
    _ = (2 / c) ^ ⌈P⌉₊ * ((⌈P⌉₊).factorial : ℝ) * Real.exp (c / 2) * Real.exp (-(c / 2) * A) := by
        rw [← h5]
        ring

/-- A box of the lateral profiles is inherited from a coordinatewise dominated point. -/
lemma innerEntryLink_box_of_dominated (T : SlowProfileList) {p : ℕ} (η : ComplexSpace p)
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

/-- At a clock pair of the wide clock room and an anchor comparable to `‖Q‖`, the actual entry at the inner endpoint
(moduli `‖q‖, 2 ‖Q‖`, inner clock `q`) is the inner entry at the profile ratio `(q/Q)^{1/d}`, up to `e^{-c ‖Q‖}`.
Proof sketch: `z := chargeArguments d q Q 0`, so `z ^ (d e) = exp (e (log q - log Q))` (`chargePower`, `Complex.exp_nat_mul`) and the
positive amplitudes of the inner point are `χ Q^{-e}` (`passageParameters`). (1) `lateral_moduli_congr` at the outer modulus
`2 ‖Q‖`: `x₁ = passagePoint S (q, Q, y) q` at `q₁ = ‖q‖` and `x₂ = innerPoint S q z y` at a `q₀` admissible for `2 ‖Q‖` and for
`R₀ := innerOuterModulus L R` (window `(max (θ, ‖q‖/4), min (‖q‖, R₀/4, ‖Q‖/2))`, nonempty since `‖Q‖ > 3 ‖q‖ > 3 θ`); `hneg`:
`χ = χ 2^{-e} exp (-e log (q/2)) exp (e log q)` (`log (q/2) = log q - log 2` for `0 < re q`), correction `δ = 2 δ · (1/2)`.
(2) `lateral_inner_anchor` between `2 ‖Q‖` and `R₀` (ratio `≤ 16`: `‖Q‖/8 ≤ R ≤ 8 ‖Q‖`), at the smaller of the two, box at the
larger (`innerPoint_mem`; at `2 ‖Q‖` the positive slots are `‖χ‖ 2^e`). (3) `lateral_moduli_congr` again from `q₀` to
`innerModulus L q R` at `R₀`. Error `Kn (1 + min)^P e^{-c min}`, `min ≥ ‖Q‖/4`. Source: `06-additive.tex:1065–1078`. -/
theorem innerEntry_link {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {θ₀ s₀ α₀ κ : ℝ}
    (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) (hs₀ : 1 ≤ s₀) (hα₀ : 0 < α₀)
    (hα₀t : α₀ ≤ L.geometry.tilt / 64) (hκ : 0 < κ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) (upper : Bool) (inv : Bool) (m : ℕ) :
    let d := additiveASlowDenominator S
    let r := additiveAChargeRadius d
    let room := additiveAChargeRoom C κ
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius))
    ∃ T decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T < ‖Q‖ →
        ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
          ‖lateralInnerValue L inv m upper ‖q‖ (2 * ‖Q‖) (passagePoint S (q, Q, (additiveAComplexBoundedCLM C w)) q) (additiveAComplexBoundedCLM C w).2.2.1 -
              innerEntry L inv m upper R q (chargeArguments d q Q 0) (additiveAComplexBoundedCLM C w)‖ ≤ constant * Real.exp (-(decay * ‖Q‖)) := by
  intro d r room
  obtain ⟨Kn, c, Pa, hKn, hc, -, hanchor⟩ := lateral_inner_anchor L inv m
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (2 / c) ^ ⌈Pa⌉₊ * ((⌈Pa⌉₊).factorial : ℝ) * Real.exp (c / 2) := ⟨_, rfl⟩
  have hM0 : 0 < M := by
    rw [hM]
    exact mul_pos (mul_pos (pow_pos (div_pos two_pos hc) _) (by exact_mod_cast Nat.factorial_pos _))
      (Real.exp_pos _)
  have hdpos : 0 < d := additiveASlowDenominator_pos S
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
  refine ⟨16 * L.geometry.threshold + 32, c / 8, Kn * M, div_pos hc (by norm_num), mul_pos hKn hM0, ?_⟩
  intro q Q hqQ hT w hw R hQR hRQ hqR
  simp only [additiveWideClockRoom, Set.mem_setOf_eq] at hqQ
  obtain ⟨hqθ, hq3, -, hs, -⟩ := hqQ
  have hre : 0 < q.re := by linarith [le_max_left 1 L.geometry.threshold]
  have hthr_re : L.geometry.threshold < q.re := by linarith [le_max_right 1 L.geometry.threshold]
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hre
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hthq : L.geometry.threshold < ‖q‖ := lt_of_lt_of_le hthr_re (Complex.re_le_norm q)
  have hXpos : 0 < ‖Q‖ := by linarith
  have hQ0 : Q ≠ 0 := norm_pos_iff.mp hXpos
  have hR0 : innerOuterModulus L R = 2 * R := by
    unfold innerOuterModulus
    exact max_eq_left (by linarith)
  have hRlo : ‖Q‖ ≤ 8 * R := by linarith
  have hRhi : R ≤ 8 * ‖Q‖ := by linarith
  have hqX : ‖q‖ < ‖Q‖ := by linarith
  -- the charge argument
  have hzn : ‖chargeArguments d q Q 0‖ ^ d = ‖q‖ / ‖Q‖ := by
    rw [← norm_pow, innerEntryLink_chargeArguments_pow hdC hq0 hQ0, norm_div]
  have hz1 : ‖chargeArguments d q Q 0‖ < 1 := by
    by_contra hcon
    push_neg at hcon
    have h1 : (1:ℝ) ≤ ‖chargeArguments d q Q 0‖ ^ d := one_le_pow₀ hcon
    rw [hzn, le_div_iff₀ hXpos, one_mul] at h1
    linarith
  have hd0 : (0:ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hr : r = 16 * (d : ℝ) + 32 := rfl
  have hInRoom : q ∈ additiveInnerRoom θ₀ α₀ upper := by
    unfold additiveInnerRoom
    exact ⟨hqθ, hs⟩
  have V1 : InnerValid θ₀ α₀ upper d r ‖Q‖ q (chargeArguments d q Q 0) := by
    unfold InnerValid
    refine ⟨hInRoom, by linarith, by rw [hr]; linarith, ?_⟩
    rw [hzn, div_mul_cancel₀ _ hXpos.ne']
    linarith
  have V2 : InnerValid θ₀ α₀ upper d r R q (chargeArguments d q Q 0) := by
    unfold InnerValid
    refine ⟨hInRoom, by linarith, by rw [hr]; linarith, ?_⟩
    rw [hzn]
    have : ‖q‖ / ‖Q‖ * R ≤ 8 * ‖q‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hXpos]
      nlinarith
    linarith
  -- admissible inner moduli
  have h4θR : 4 * L.geometry.threshold < innerOuterModulus L R := by rw [hR0]; linarith
  have hqR0 : ‖q‖ < innerOuterModulus L R := by rw [hR0]; linarith
  have hqmAdm : InnerAdmissible L q (innerModulus L q R) (innerOuterModulus L R) :=
    innerEntryLink_mid_admissible L hthq hqpos h4θR hqR0
  have h4θ1 : 4 * L.geometry.threshold < min (2 * ‖Q‖) (innerOuterModulus L R) :=
    lt_min (by linarith) h4θR
  have hqR1 : ‖q‖ < min (2 * ‖Q‖) (innerOuterModulus L R) := lt_min (by linarith) hqR0
  obtain ⟨q0, hq0adm⟩ : ∃ q₀, InnerAdmissible L q q₀ (min (2 * ‖Q‖) (innerOuterModulus L R)) :=
    ⟨_, innerEntryLink_mid_admissible L hthq hqpos h4θ1 hqR1⟩
  have hq0a : InnerAdmissible L q q0 (2 * ‖Q‖) :=
    innerEntryLink_adm_mono hq0adm (min_le_left _ _)
  have hq0b : InnerAdmissible L q q0 (innerOuterModulus L R) :=
    innerEntryLink_adm_mono hq0adm (min_le_right _ _)
  have hq0θ : L.geometry.threshold < q0 := by
    unfold InnerAdmissible at hq0a
    exact hq0a.1
  have h4q0a : 4 * q0 < 2 * ‖Q‖ := by
    unfold InnerAdmissible at hq0a
    exact hq0a.2.2.2
  have h4q0b : 4 * q0 < innerOuterModulus L R := by
    unfold InnerAdmissible at hq0b
    exact hq0b.2.2.2
  have hqmθ : L.geometry.threshold < innerModulus L q R := by
    unfold InnerAdmissible at hqmAdm
    exact hqmAdm.1
  have hqm4 : 4 * innerModulus L q R < innerOuterModulus L R := by
    unfold InnerAdmissible at hqmAdm
    exact hqmAdm.2.2.2
  -- the inner point in the parameter domain
  have hI1 := innerPoint_mem P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper inv m R ‖Q‖ q0 (2 * ‖Q‖) q
    (chargeArguments d q Q 0) w V1 hw hq0a (Or.inl le_rfl)
  have hI2 := innerPoint_mem P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper inv m R R q0 (innerOuterModulus L R) q
    (chargeArguments d q Q 0) w V2 hw hq0b (Or.inl hR0.le)
  have hI3 := innerPoint_mem P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper inv m R R (innerModulus L q R)
    (innerOuterModulus L R) q (chargeArguments d q Q 0) w V2 hw hqmAdm (Or.inl hR0.le)
  have hreh : 0 < (q / 2).re := hI1.2.2.1
  obtain ⟨hmem1, -, hreh, -, hv⟩ := hI1
  have hin1 := hmem1
  obtain ⟨-, -, hbx1⟩ := hmem1
  obtain ⟨hmem2, -, -, -, -⟩ := hI2
  obtain ⟨hmem3, -, -, -, -⟩ := hI3
  set y := additiveAComplexBoundedCLM C w with hy
  set x2 := innerPoint S q (chargeArguments d q Q 0) y with hx2def
  set x1 := passagePoint S (q, Q, y) q with hx1def
  -- the passage point at the frozen modulus `‖q‖` and the outer modulus `2 ‖Q‖`
  have hpoly : q ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt
      ‖q‖ (2 * ‖Q‖) upper :=
    innerEntryLink_polygon L.geometry upper hre hα₀.le hα₀t hs hq3
  have hinner1 : q ∈ L.geometry.innerRoom upper ‖q‖ (2 * ‖Q‖) := by
    unfold AdditiveLateralGeometry.innerRoom
    exact ⟨hpoly, by linarith, by linarith⟩
  have hdom1 : q ∈ L.geometry.domain upper ‖q‖ (2 * ‖Q‖) := by
    unfold AdditiveLateralGeometry.domain additiveExtendedPolygon
    exact Set.mem_union_left _ (Set.mem_union_left _ hpoly)
  have hbox1 : x1.2.2 ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius
      L.parameterRadius (2 * ‖Q‖) := by
    refine innerEntryLink_box_of_dominated S.slow (complexify S.parameterCenter) L.profileRadius
      L.parameterRadius (2 * ‖Q‖) _ _ ?_ ?_ hbx1
    · intro i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · rw [innerEntryLink_weight_castSucc]
        rcases lt_or_ge (S.slow.exponent j) 0 with he | he
        · have hnp : ¬ 0 < S.slow.exponent j := by linarith
          have hf : x1.2.2 (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) = y.2.1 j := by
            rw [hx1def]
            show passageParameters S Q y.1 y.2.1 y.2.2.2 _ = _
            rw [innerEntryLink_pp_castSucc, if_pos he, mul_one]
          have hg : x2.2.2 (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) =
              y.2.1 j * Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log 2) := by
            rw [hx2def]
            show innerAmplitudes S q (chargeArguments d q Q 0) y _ = _
            rw [innerEntryLink_ia_castSucc, if_pos he]
          rw [hf, hg, if_neg hnp]
          simp only [mul_one]
          rw [norm_mul]
          exact le_mul_of_one_le_right (norm_nonneg _) (innerEntryLink_one_le_norm_exp_log_two he)
        · have heq : x1.2.2 (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) =
              x2.2.2 (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) :=
            innerEntryLink_amp_eq hdC hq0 hQ0 rfl y j he (innerEntryLink_pos_cast S j he)
          rw [heq]
      · have hneg1 : ¬ (0 : ℚ) < -1 := by norm_num
        rw [innerEntryLink_weight_last, if_neg hneg1]
        have hf : x1.2.2 (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = y.1 := by
          rw [hx1def]
          show passageParameters S Q y.1 y.2.1 y.2.2.2 _ = _
          rw [innerEntryLink_pp_last]
        have hg : x2.2.2 (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = 2 * y.1 := by
          rw [hx2def]
          show innerAmplitudes S q (chargeArguments d q Q 0) y _ = _
          rw [innerEntryLink_ia_last]
        rw [hf, hg]
        simp only [mul_one]
        rw [norm_mul]
        have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [h2]
        linarith [norm_nonneg y.1]
    · intro k
      rw [hx1def, hx2def]
      show passageParameters S Q y.1 y.2.1 y.2.2.2 _ = innerAmplitudes S q (chargeArguments d q Q 0) y _
      simp [passageParameters, innerAmplitudes]
  have hx₁ : x1 ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper ‖q‖
      (2 * ‖Q‖) := by
    unfold additiveAParameterDomain
    exact ⟨hinner1, hdom1, hbox1⟩
  have hq2 : q / 2 ≠ 0 := div_ne_zero hq0 two_ne_zero
  have hposA : ∀ i : Fin (S.slow.count + 1), 0 < additiveSlowWeight S.slow i →
      x1.2.2 (Fin.castAdd S.ordinaryDimension i) = x2.2.2 (Fin.castAdd S.ordinaryDimension i) := by
    intro i hi
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · rw [innerEntryLink_weight_castSucc] at hi
      exact innerEntryLink_amp_eq hdC hq0 hQ0 rfl y j hi.le (innerEntryLink_pos_cast S j hi.le)
    · rw [innerEntryLink_weight_last] at hi
      norm_num at hi
  have hnegA : ∀ i : Fin (S.slow.count + 1), ¬ 0 < additiveSlowWeight S.slow i →
      x1.2.2 (Fin.castAdd S.ordinaryDimension i) * Complex.exp (-(additiveSlowWeight S.slow i : ℂ) * Complex.log x1.1) =
        x2.2.2 (Fin.castAdd S.ordinaryDimension i) * Complex.exp (-(additiveSlowWeight S.slow i : ℂ) * Complex.log x2.1) := by
    intro i hi
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · rw [innerEntryLink_weight_castSucc] at hi ⊢
      rcases lt_or_ge (S.slow.exponent j) 0 with he | he
      · have hf : x1.2.2 (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) = y.2.1 j := by
          rw [hx1def]
          show passageParameters S Q y.1 y.2.1 y.2.2.2 _ = _
          rw [innerEntryLink_pp_castSucc, if_pos he, mul_one]
        have hg : x2.2.2 (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) =
            y.2.1 j * Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log 2) := by
          rw [hx2def]
          show innerAmplitudes S q (chargeArguments d q Q 0) y _ = _
          rw [innerEntryLink_ia_castSucc, if_pos he]
        have h1 : x1.1 = q := rfl
        have h2 : x2.1 = q / 2 := rfl
        rw [hf, hg, h1, h2, innerEntryLink_exp_split hq0 (S.slow.exponent j)]
        ring
      · have he0 : S.slow.exponent j = 0 := le_antisymm (not_lt.mp hi) he
        have heq : x1.2.2 (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) =
            x2.2.2 (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) :=
          innerEntryLink_amp_eq hdC hq0 hQ0 rfl y j he (innerEntryLink_pos_cast S j he)
        rw [heq, he0]
        simp
    · rw [innerEntryLink_weight_last] at hi ⊢
      have hf : x1.2.2 (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = y.1 := by
        rw [hx1def]
        show passageParameters S Q y.1 y.2.1 y.2.2.2 _ = _
        rw [innerEntryLink_pp_last]
      have hg : x2.2.2 (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = 2 * y.1 := by
        rw [hx2def]
        show innerAmplitudes S q (chargeArguments d q Q 0) y _ = _
        rw [innerEntryLink_ia_last]
      have e1 : Complex.exp (-(((-1 : ℚ)) : ℂ) * Complex.log q) = q := by
        rw [show -(((-1 : ℚ)) : ℂ) * Complex.log q = Complex.log q by push_cast; ring]
        exact Complex.exp_log hq0
      have e2 : Complex.exp (-(((-1 : ℚ)) : ℂ) * Complex.log (q / 2)) = q / 2 := by
        rw [show -(((-1 : ℚ)) : ℂ) * Complex.log (q / 2) = Complex.log (q / 2) by push_cast; ring]
        exact Complex.exp_log hq2
      have h1 : x1.1 = q := rfl
      have h2 : x2.1 = q / 2 := rfl
      rw [hf, hg, h1, h2, e1, e2]
      ring
  have hordA : ∀ i : Fin S.ordinaryDimension,
      x1.2.2 (Fin.natAdd (S.slow.count + 1) i) = x2.2.2 (Fin.natAdd (S.slow.count + 1) i) := by
    intro i
    rw [hx1def, hx2def]
    show passageParameters S Q y.1 y.2.1 y.2.2.2 _ = innerAmplitudes S q (chargeArguments d q Q 0) y _
    simp [passageParameters, innerAmplitudes]
  have eqA := lateral_moduli_congr L inv m upper hthq (by linarith) hq0θ h4q0a hx₁ hin1 rfl hre hreh
    hposA hnegA hordA hv
  have eqC := lateral_moduli_congr L inv m upper hq0θ h4q0b hqmθ hqm4 hmem2 hmem3 rfl hreh hreh
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) hv
  -- the anchor between the outer moduli `2 ‖Q‖` and `innerOuterModulus L R`
  have hanch : ∀ A B : ℝ, A ≤ B → B ≤ 16 * A → ‖q‖ ≤ A → 4 * q0 < A →
      x2 ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q0 A →
      x2 ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q0 B →
      ‖lateralInnerValue L inv m upper q0 A x2 y.2.2.1 - lateralInnerValue L inv m upper q0 B x2 y.2.2.1‖ ≤
        Kn * (1 + A) ^ Pa * Real.exp (-c * A) := by
    intro A B hAB hBA hqA h4A hdA hdB
    obtain ⟨-, -, hbB⟩ := hdB
    exact hanchor upper q0 A B x2 y.2.2.1 hq0θ h4A hAB hBA hdA hbB hre hqA
      rfl (angle_tilt_of_le hα₀t hre upper hs)
      (innerPoint_last_le S q _ y (room_correction_le_half P hc' hcc C hw)) hv
  -- the polynomial and exponential loss on the anchor interval
  have hdec : ∀ A : ℝ, ‖Q‖ / 4 ≤ A →
      Kn * (1 + A) ^ Pa * Real.exp (-c * A) ≤ Kn * M * Real.exp (-(c / 8 * ‖Q‖)) := by
    intro A hA
    have hA0 : 0 ≤ A := le_trans (by positivity) hA
    have hp := innerEntryLink_poly_exp c Pa hc hA0
    rw [← hM] at hp
    have hexp : Real.exp (-(c / 2) * A) ≤ Real.exp (-(c / 8 * ‖Q‖)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hA hc.le]
    calc Kn * (1 + A) ^ Pa * Real.exp (-c * A) = Kn * ((1 + A) ^ Pa * Real.exp (-c * A)) := by ring
      _ ≤ Kn * (M * Real.exp (-(c / 2) * A)) := mul_le_mul_of_nonneg_left hp hKn.le
      _ ≤ Kn * (M * Real.exp (-(c / 8 * ‖Q‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hM0.le) hKn.le
      _ = Kn * M * Real.exp (-(c / 8 * ‖Q‖)) := by ring
  have hA1 : ‖Q‖ / 4 ≤ 2 * ‖Q‖ := by linarith [norm_nonneg Q]
  have hA2 : ‖Q‖ / 4 ≤ innerOuterModulus L R := by rw [hR0]; linarith
  have hbound : ‖lateralInnerValue L inv m upper q0 (2 * ‖Q‖) x2 y.2.2.1 -
      lateralInnerValue L inv m upper q0 (innerOuterModulus L R) x2 y.2.2.1‖ ≤
        Kn * M * Real.exp (-(c / 8 * ‖Q‖)) := by
    rcases le_total (2 * ‖Q‖) (innerOuterModulus L R) with h | h
    · exact (hanch _ _ h (by rw [hR0]; linarith) (by linarith) h4q0a hin1 hmem2).trans (hdec _ hA1)
    · rw [norm_sub_rev]
      exact (hanch _ _ h (by rw [hR0]; linarith) (by rw [hR0]; linarith) h4q0b hmem2 hin1).trans
        (hdec _ hA2)
  have final : ‖lateralInnerValue L inv m upper ‖q‖ (2 * ‖Q‖) x1 y.2.2.1 -
      lateralInnerValue L inv m upper (innerModulus L q R) (innerOuterModulus L R) x2 y.2.2.1‖ ≤
        Kn * M * Real.exp (-(c / 8 * ‖Q‖)) := by
    rw [eqA, ← eqC]
    exact hbound
  exact final

end Hilbert16.AdditiveA
