import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveA.Pending.ParametersBox
import Hilbert16.AdditiveA.Pending.PolygonObstacle
import Hilbert16.AdditiveB.ChargeBaseFlow
import Hilbert16.AdditiveB.ChargeCoreFraction
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.AdditiveB.ComparisonDefs
import Hilbert16.AdditiveB.ComplexPassage
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyMirror
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.GeomProfileCongr
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualAnchorWide
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualCongr
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualInnerDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualInnerPointMem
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
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBTailRequest
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Dimension
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Index
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # The residual tails at the inner point and at the actual inner endpoint -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom InnerValid chargeArguments chargePower)
open scoped BigOperators

/-- The numerator of `e D`, for a rational `e ≥ 0` whose denominator divides `D`, is the natural number `e D`. -/
private lemma residualEntry_natCast_mul (e : ℚ) (D : ℕ) (hD : e.den ∣ D) (he : 0 ≤ e) :
    (((e * (D : ℚ)).num.toNat : ℕ) : ℂ) = (e : ℂ) * (D : ℂ) := by
  obtain ⟨m, rfl⟩ := hD
  have h1 : e * ((e.den * m : ℕ) : ℚ) = ((e.num * (m : ℤ) : ℤ) : ℚ) := by
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  have hnum : 0 ≤ e.num * (m : ℤ) := mul_nonneg (Rat.num_nonneg.mpr he) (by positivity)
  have h2 : (((e * ((e.den * m : ℕ) : ℚ)).num.toNat : ℕ) : ℂ) =
      ((e.num * (m : ℤ) : ℤ) : ℂ) := by
    rw [h1, Rat.num_intCast]
    exact_mod_cast Int.toNat_of_nonneg hnum
  have h3 := congrArg (fun t : ℚ => (t : ℂ)) h1
  push_cast at h3
  rw [h2]
  push_cast
  exact h3.symm

/-- Every slow denominator divides the common denominator of the model. -/
private lemma residualEntry_denominator_dvd_slow (S : AdditiveBSpec) (j : Fin S.slow.count) :
    (S.slow.exponent j).den ∣ additiveBDenominator S := by
  unfold additiveBDenominator
  exact dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _) _

/-- The positive amplitude exponent: `N = e d` as a natural number cast to `ℂ`. -/
private lemma residualEntry_pos_cast (S : AdditiveBSpec) (j : Fin S.slow.count)
    (hj : 0 ≤ S.slow.exponent j) :
    ((residualPositivePower S j : ℕ) : ℂ) =
      (S.slow.exponent j : ℂ) * ((additiveBDenominator S : ℕ) : ℂ) := by
  have hden : (S.slow.exponent j).den ∣ additiveBDenominator S :=
    residualEntry_denominator_dvd_slow S j
  obtain ⟨k, hk⟩ := hden
  have hkey : S.slow.exponent j * (additiveBDenominator S : ℚ) =
      ((((S.slow.exponent j).num * (k : ℤ)) : ℤ) : ℚ) := by
    rw [hk]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  have hnn : 0 ≤ (S.slow.exponent j).num * (k : ℤ) :=
    mul_nonneg (Rat.num_nonneg.2 hj) (by positivity)
  have hN : ((residualPositivePower S j : ℕ) : ℤ) =
      (S.slow.exponent j).num * (k : ℤ) := by
    unfold residualPositivePower
    rw [hkey, Rat.num_intCast, Int.toNat_of_nonneg hnn]
  have hQ : ((residualPositivePower S j : ℕ) : ℚ) =
      S.slow.exponent j * (additiveBDenominator S : ℚ) := by
    rw [hkey]
    exact_mod_cast hN
  have hR := congrArg (fun t : ℚ => (t : ℂ)) hQ
  push_cast at hR
  exact hR

/-- The charge arguments: `z = (q/Q)^{1/d}` written through the principal logarithms. -/
private lemma residualEntry_chargeArguments {q Q : ℂ} (d : ℕ) (hq : q ≠ 0) (hQ : Q ≠ 0) :
    chargeArguments d q Q 0 = Complex.exp (Complex.log q / d - Complex.log Q / d) := by
  show chargePower d 1 q * chargePower d (-1) Q = _
  unfold chargePower
  rw [Complex.cpow_def_of_ne_zero hq, Complex.cpow_def_of_ne_zero hQ, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The `d`-th power of the charge argument `z` is the ratio `q / Q`. -/
private lemma residualEntry_chargeArguments_pow {q Q : ℂ} {d : ℕ} (hd : (d : ℂ) ≠ 0)
    (hq : q ≠ 0) (hQ : Q ≠ 0) :
    chargeArguments d q Q 0 ^ d = q / Q := by
  rw [residualEntry_chargeArguments d hq hQ, ← Complex.exp_nat_mul]
  have h : (d : ℂ) * (Complex.log q / d - Complex.log Q / d) =
      Complex.log q - Complex.log Q := by
    rw [mul_sub, mul_div_cancel₀ _ hd, mul_div_cancel₀ _ hd]
  rw [h, Complex.exp_sub, Complex.exp_log hq, Complex.exp_log hQ]

/-- A positive slow amplitude: `z^n exp(-e log q) = exp(-e log Q)` when `n = e d`. -/
private lemma residualEntry_amp {q Q : ℂ} {d : ℕ} (hd : (d : ℂ) ≠ 0) (hq : q ≠ 0) (hQ : Q ≠ 0)
    (e : ℚ) (n : ℕ) (hn : (n : ℂ) = (e : ℂ) * (d : ℂ)) :
    chargeArguments d q Q 0 ^ n * Complex.exp (-(e : ℂ) * Complex.log q) =
      Complex.exp (-(e : ℂ) * Complex.log Q) := by
  rw [residualEntry_chargeArguments d hq hQ, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  rw [hn]
  have hmul : (d : ℂ) * (Complex.log q / d - Complex.log Q / d) =
      Complex.log q - Complex.log Q := by
    rw [mul_sub, mul_div_cancel₀ _ hd, mul_div_cancel₀ _ hd]
  calc (e : ℂ) * (d : ℂ) * (Complex.log q / d - Complex.log Q / d) +
        (-(e : ℂ) * Complex.log q)
      = (e : ℂ) * ((d : ℂ) * (Complex.log q / d - Complex.log Q / d)) +
        (-(e : ℂ) * Complex.log q) := by ring
    _ = (e : ℂ) * (Complex.log q - Complex.log Q) + (-(e : ℂ) * Complex.log q) := by rw [hmul]
    _ = -(e : ℂ) * Complex.log Q := by ring

/-- Splitting the logarithm of `q` as `log 2 + log (q/2)`. -/
private lemma residualEntry_exp_split {q : ℂ} (hq : q ≠ 0) (e : ℚ) :
    Complex.exp (-(e : ℂ) * Complex.log q) =
      Complex.exp (-(e : ℂ) * Complex.log 2) *
        Complex.exp (-(e : ℂ) * Complex.log (q / 2)) := by
  rw [← Complex.exp_add]
  congr 1
  have hq2 : q / 2 ≠ 0 := div_ne_zero hq two_ne_zero
  have h2 : Complex.log q = Complex.log 2 + Complex.log (q / 2) := by
    have h := Complex.log_ofReal_mul (r := 2) (by norm_num) hq2
    have e2 : ((2 : ℝ) : ℂ) * (q / 2) = q := by push_cast; ring
    rw [e2] at h
    have hl : ((Real.log 2 : ℝ) : ℂ) = Complex.log 2 := by
      have := Complex.ofReal_log (x := 2) (by norm_num)
      simpa using this
    rw [h, hl]
  rw [h2]
  ring

/-- The exponential factor `exp(-e log 2)` is at least one for a negative exponent. -/
private lemma residualEntry_one_le_norm_exp_log_two {e : ℚ} (he : e < 0) :
    1 ≤ ‖Complex.exp (-(e : ℂ) * Complex.log 2)‖ := by
  rw [Complex.norm_exp]
  apply Real.one_le_exp
  have he' : (e : ℝ) < 0 := by exact_mod_cast he
  have hre : (-(e : ℂ) * Complex.log 2).re = -(e : ℝ) * Real.log 2 := by
    simp [Complex.log_re]
  rw [hre]
  exact mul_nonneg (by linarith) (Real.log_nonneg (by norm_num))

/-- The passage amplitudes at a slow index. -/
private lemma residualEntry_pp_slow {S : AdditiveBSpec} (q Q w : ℂ) (y : AdditiveBBoundedPoint S)
    (u : ℂ) (j : Fin S.slow.count) :
    (passagePointB S q Q w y u).1.2.2 (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) =
      (if 0 < S.slow.exponent j then
        y.2.1 j * Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log Q)
      else y.2.1 j) := by
  rw [passagePointB]
  exact (Fin.append_left _ _ _).trans (Fin.append_left _ _ j)

/-- The passage amplitudes at the logarithmic correction slot. -/
private lemma residualEntry_pp_last {S : AdditiveBSpec} (q Q w : ℂ) (y : AdditiveBBoundedPoint S)
    (u : ℂ) :
    (passagePointB S q Q w y u).1.2.2
      (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = y.1 := by
  rw [passagePointB]
  exact (Fin.append_left _ _ _).trans (Fin.append_right _ _ 0)

/-- The passage amplitudes at an ordinary index. -/
private lemma residualEntry_pp_ord {S : AdditiveBSpec} (q Q w : ℂ) (y : AdditiveBBoundedPoint S)
    (u : ℂ) (i : Fin S.ordinaryDimension) :
    (passagePointB S q Q w y u).1.2.2 (Fin.natAdd (S.slow.count + 1) i) = y.2.2.2.2.2 i := by
  rw [passagePointB]
  exact Fin.append_right _ _ i

/-- The inner amplitudes at a slow index. -/
private lemma residualEntry_ia_slow {S : AdditiveBSpec} (q z : ℂ) (y : AdditiveBBoundedPoint S)
    (j : Fin S.slow.count) :
    residualInnerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) =
      y.2.1 j * (if S.slow.exponent j < 0 then
        Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log 2)
      else z ^ residualPositivePower S j *
        Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q)) := by
  rw [residualInnerAmplitudes, Fin.append_left]
  exact Fin.append_left _ _ j

/-- The inner amplitudes at the logarithmic correction slot. -/
private lemma residualEntry_ia_last {S : AdditiveBSpec} (q z : ℂ) (y : AdditiveBBoundedPoint S) :
    residualInnerAmplitudes S q z y
      (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = 2 * y.1 := by
  rw [residualInnerAmplitudes, Fin.append_left]
  exact Fin.append_right _ _ 0

/-- The inner amplitudes at an ordinary index. -/
private lemma residualEntry_ia_ord {S : AdditiveBSpec} (q z : ℂ) (y : AdditiveBBoundedPoint S)
    (i : Fin S.ordinaryDimension) :
    residualInnerAmplitudes S q z y (Fin.natAdd (S.slow.count + 1) i) = y.2.2.2.2.2 i := by
  rw [residualInnerAmplitudes]
  exact Fin.append_right _ _ i

private lemma residualEntry_weight_castSucc (T : SlowProfileList) (j : Fin T.count) :
    additiveSlowWeight T (Fin.castSucc j) = T.exponent j := by
  rw [additiveSlowWeight]
  exact Fin.append_left _ _ j

private lemma residualEntry_weight_last (T : SlowProfileList) :
    additiveSlowWeight T (Fin.last T.count) = -1 := by
  rw [additiveSlowWeight]
  exact Fin.append_right _ _ 0

/-- At a nonnegative slow exponent, the passage point and the inner point have the same amplitude. -/
private lemma residualEntry_amp_eq {S : AdditiveBSpec} {q Q : ℂ} {d : ℕ} (hd : (d : ℂ) ≠ 0)
    (hq : q ≠ 0) (hQ : Q ≠ 0) (y : AdditiveBBoundedPoint S) (u : ℂ) (j : Fin S.slow.count)
    (he : 0 ≤ S.slow.exponent j)
    (hcast : ((residualPositivePower S j : ℕ) : ℂ) = (S.slow.exponent j : ℂ) * (d : ℂ)) :
    (passagePointB S q Q q y u).1.2.2 (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) =
      residualInnerAmplitudes S q (chargeArguments d q Q 0) y
        (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) := by
  by_cases hpos : 0 < S.slow.exponent j
  · rw [residualEntry_pp_slow, residualEntry_ia_slow, if_pos hpos, if_neg (not_lt.mpr he)]
    have hamp := residualEntry_amp hd hq hQ (S.slow.exponent j) (residualPositivePower S j) hcast
    rw [← hamp]
  · have he0 : S.slow.exponent j = 0 := le_antisymm (not_lt.mp hpos) he
    have hN : residualPositivePower S j = 0 := by
      rw [he0] at hcast
      simp only [Rat.cast_zero, zero_mul] at hcast
      exact_mod_cast hcast
    rw [residualEntry_pp_slow, residualEntry_ia_slow, if_neg hpos, if_neg (not_lt.mpr he), he0, hN]
    simp [pow_zero, Complex.exp_zero]

/-- Admissible inner moduli exist between the inner clock and any larger outer modulus. -/
private lemma residualEntry_mid_admissible {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) {q : ℂ} {Rb : ℝ}
    (h1 : T.geometry.threshold < ‖q‖) (h2 : 0 < ‖q‖) (h3 : 4 * T.geometry.threshold < Rb)
    (h4 : ‖q‖ < Rb) :
    ResidualInnerAdmissible T q
      ((max T.geometry.threshold (‖q‖ / 4) + min ‖q‖ (Rb / 4)) / 2) Rb := by
  have hA : max T.geometry.threshold (‖q‖ / 4) < min ‖q‖ (Rb / 4) :=
    max_lt (lt_min h1 (by linarith)) (lt_min (by linarith) (by linarith))
  have hB1 := le_max_left T.geometry.threshold (‖q‖ / 4)
  have hB2 := le_max_right T.geometry.threshold (‖q‖ / 4)
  have hC1 := min_le_left ‖q‖ (Rb / 4)
  have hC2 := min_le_right ‖q‖ (Rb / 4)
  unfold ResidualInnerAdmissible
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Admissibility passes to a larger outer modulus. -/
private lemma residualEntry_adm_mono {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} {q : ℂ} {q₀ R₁ R₀ : ℝ}
    (h : ResidualInnerAdmissible T q q₀ R₁) (hR : R₁ ≤ R₀) :
    ResidualInnerAdmissible T q q₀ R₀ := by
  unfold ResidualInnerAdmissible at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, lt_of_lt_of_le h.2.2.2 hR⟩

/-- The endpoint clears the obstacle line of the polygon at the frozen modulus `‖q‖`. -/
private lemma residualEntry_clear_obstacle (G : AdditiveLateralGeometry) {q : ℂ} {α : ℝ}
    (upper : Bool) (hre : 0 < q.re) (hα : 0 ≤ α) (hαt : α ≤ G.tilt / 64)
    (hs : -(α * q.re) < (if upper then q.im else -q.im)) :
    G.obstacle * ‖q‖ - G.tilt * |q.re| < (if upper then q.im else -q.im) := by
  have hy : |q.im| ≤ ‖q‖ := Complex.abs_im_le_norm q
  have hn : ‖q‖ ≤ |q.re| + |q.im| := Complex.norm_le_abs_re_add_abs_im q
  have hxa : |q.re| = q.re := abs_of_pos hre
  have hG3 := G.obstacle_small
  have hG4 := G.obstacle_positive
  have hG5 := G.tilt_positive
  have hG6 := G.tilt_small
  have hc1 : G.obstacle * (1 + α) + α < G.tilt := by nlinarith
  set s := (if upper then q.im else -q.im) with hsdef
  have habs : |q.im| = |s| := by
    rw [hsdef]
    cases upper <;> simp [abs_neg]
  rcases le_total 0 s with hs0 | hs0
  · rw [abs_of_nonneg hs0] at habs
    have hnorm : ‖q‖ ≤ q.re + s := by linarith
    have hm : G.obstacle * ‖q‖ ≤ G.obstacle * (q.re + s) :=
      mul_le_mul_of_nonneg_left hnorm hG4.le
    nlinarith [mul_pos hre (sub_pos.mpr hG5),
      mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ 1 - G.obstacle)]
  · rw [abs_of_nonpos hs0] at habs
    have hnorm : ‖q‖ ≤ (1 + α) * q.re := by nlinarith
    have hm : G.obstacle * ‖q‖ ≤ G.obstacle * ((1 + α) * q.re) :=
      mul_le_mul_of_nonneg_left hnorm hG4.le
    nlinarith [mul_pos hre (sub_pos.mpr hc1)]

/-- A point of modulus at most twice the outer modulus that clears the obstacle line at a frozen
modulus `qf ≤ ‖q‖` lies in that polygon. -/
private lemma residualEntry_in_polygon (G : AdditiveLateralGeometry) (upper : Bool) {q : ℂ}
    {α qf Rout : ℝ} (hre : 0 < q.re) (hα : 0 ≤ α) (hαt : α ≤ G.tilt / 64)
    (hs : -(α * q.re) < (if upper then q.im else -q.im)) (hqf0 : 0 ≤ qf) (hqf : qf ≤ ‖q‖)
    (hR : 0 < Rout) (hw : ‖q‖ ≤ 2 * Rout) :
    q ∈ additivePolygon G.factor G.slope G.obstacle G.tilt qf Rout upper := by
  have hobs_q := residualEntry_clear_obstacle G upper hre hα hαt hs
  have hobs : G.obstacle * qf - G.tilt * |q.re| < (if upper then q.im else -q.im) := by
    rcases eq_or_lt_of_le hqf with h | h
    · rw [h]
      exact hobs_q
    · have hlt : G.obstacle * qf < G.obstacle * ‖q‖ :=
        mul_lt_mul_of_pos_left h G.obstacle_positive
      linarith
  exact Hilbert16.AdditiveA.mem_additivePolygon_of_obstacle G.factor_large G.slope_large hR hw hobs

/-- A box of the lateral profiles is inherited from a coordinatewise dominated point. -/
private lemma residualEntry_box_of_dominated (T : SlowProfileList) {p : ℕ} (η : ComplexSpace p)
    (pr parR R : ℝ) (f g : ComplexSpace (T.count + 1 + p))
    (hcoord : ∀ i : Fin (T.count + 1),
      ‖f (Fin.castAdd p i) * (if 0 < additiveSlowWeight T i then
        (Real.rpow R (additiveSlowWeight T i : ℝ) : ℂ) else 1)‖ ≤
        ‖g (Fin.castAdd p i) * (if 0 < additiveSlowWeight T i then
          (Real.rpow R (additiveSlowWeight T i : ℝ) : ℂ) else 1)‖)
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

/-- A fast monomial is bounded by the radius to the total degree. -/
private lemma residualEntry_norm_fastMonomial {n : ℕ} (v : ComplexSpace n) (μ : Fin n → ℕ) :
    ‖fastMonomial v μ‖ ≤ ‖v‖ ^ additiveFastDegree μ := by
  simp only [fastMonomial, norm_prod, norm_pow, additiveFastDegree]
  calc
    ∏ i, ‖v i‖ ^ μ i ≤ ∏ i, ‖v‖ ^ μ i := Finset.prod_le_prod₀
      (fun _ _ => pow_nonneg (norm_nonneg _) _)
      (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) _)
    _ = ‖v‖ ^ ∑ i, μ i := Finset.prod_pow_eq_pow_sum Finset.univ μ ‖v‖

set_option maxHeartbeats 8000000 in
/-- At the actual charge arguments, the fixed-right tail at the actual inner endpoint of the dummy flow (moduli `(‖q‖, 16 R)`, clock `q`)
is within `e^{-c ‖Q‖}` of the tail at the inner point, uniformly in the state of the state room.
Proof sketch (as `AdditiveA.innerEntry_link`). At `z = (q/Q)^{1/d}` the inner amplitudes reproduce the actual lateral profiles at
the clock `q / 2` (`z^{d e} q^{-e} = Q^{-e}`, the factors `2^{∓…}`), so `residual_moduli_congr` (profiles equal on the common domain)
identifies the actual tail at `(‖q‖, 16 R)` with the tail at `(q₀, 16 R)` for an admissible `q₀` and the clock `q / 2`; the outer moduli
`16 R` and `residualOuterModulus θ₀ R` (ratio `≤ 8`) are compared in at most four doublings by `residual_anchor_wide` at the actual point (the
profile box at `16 R` holds for the actual amplitudes: `|χ| (16 R/‖Q‖)^e ≤ |χ| 128^e`, core fraction), each `≤ C (1 + R)^P e^{-c R}`, and
`R ≥ ‖Q‖/8`. Summed over the tail with `‖e^m‖ ≤ (fastRadius/8)^{|m|}`. Source: `06-additive.tex:594–664,1160–1166`. -/
theorem residualInnerEntry_link
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) (kind : Bool) (n : Fin S.right.count → ℕ) :
    let d := additiveBDenominator S
    let r := additiveBChargeRadius d
    let θ₀ := additiveBChargeTheta0 Pc
    let α₀ := additiveBChargeAngle0 Pc
    let room := additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    let s₀ := additiveBChargeSlope0 S Pc
    ∃ T₀ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T₀ < ‖Q‖ →
        ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
        ∀ u ∈ Metric.ball (S.stateCenter : ℂ) (residualStateRadius A),
          ‖T.rightTail kind n upper ‖q‖ (16 * R) (passagePointB S q Q q (additiveBComplexBounded C w) u)
              (additiveBComplexBounded C w).2.2.1 -
            residualInnerEntry T θ₀ kind n upper R q (chargeArguments d q Q 0) (additiveBComplexBounded C w) u‖ ≤
            constant * Real.exp (-(decay * ‖Q‖)) := by
  intro d r θ₀ α₀ room s₀
  obtain ⟨c, M, hc, hM, hsum, hanchor⟩ := residual_anchor_wide T kind (.right n)
  set Ctail : ℝ := ∑' ν, M ν * (T.fastRadius / 2) ^ additiveFastDegree ν
  have hCtail0 : 0 ≤ Ctail := by
    refine tsum_nonneg ?_
    intro ν
    exact mul_nonneg (hM ν) (pow_nonneg (div_nonneg T.fastRadius_positive.le (by norm_num)) _)
  refine ⟨16 * θ₀, c / 4, Ctail + 1, div_pos hc (by norm_num),
    add_pos_of_nonneg_of_pos hCtail0 zero_lt_one, ?_⟩
  intro q Q hqQ hTQ w hw R hQR hRQ hqR u hu
  simp only [additiveWideClockRoom, Set.mem_ofPred_eq] at hqQ
  obtain ⟨hqθ, hq3, -, hs, -⟩ := hqQ
  have hθ3 : (3 : ℝ) ≤ θ₀ := by
    rw [show θ₀ = additiveBChargeTheta0 Pc from rfl, additiveBChargeTheta0]
    exact le_max_left _ _
  have hre : 0 < q.re := by linarith
  have hthθ : T.geometry.threshold < θ₀ :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_right 1 T.geometry.threshold) Pc.threshold_large)
      (le_max_right 3 Pc.threshold)
  have hqpos : 0 < ‖q‖ := lt_of_lt_of_le hre (Complex.re_le_norm q)
  have hq0 : q ≠ 0 := norm_pos_iff.mp hqpos
  have hQpos : 0 < ‖Q‖ := by linarith
  have hQ0 : Q ≠ 0 := norm_pos_iff.mp hQpos
  have hRpos : 0 < R := by linarith
  have hRθ : 2 * θ₀ < R := by linarith
  have houter : residualOuterModulus θ₀ R = 2 * R := by
    unfold residualOuterModulus
    exact max_eq_left (by linarith)
  have hdpos : 0 < d := additiveBDenominator_pos S
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hαpos : 0 < α₀ := additiveBChargeAngle0_pos Pc
  have hαt : α₀ ≤ T.geometry.tilt / 64 :=
    (additiveBChargeAngle0_le_angle Pc).trans Pc.angle_small
  set z : ℂ := chargeArguments d q Q 0
  have hzpow : z ^ d = q / Q := by
    simpa [z] using residualEntry_chargeArguments_pow hdC hq0 hQ0
  have hzn : ‖z‖ ^ d = ‖q‖ / ‖Q‖ := by
    rw [← Complex.norm_pow, hzpow, Complex.norm_div]
  have hzlt1 : ‖z‖ < 1 := by
    by_contra hge
    have h1 : (1 : ℝ) ≤ ‖z‖ := le_of_not_gt hge
    have hpow : (1 : ℝ) ≤ ‖z‖ ^ d := one_le_pow₀ h1
    rw [hzn] at hpow
    have hdiv : ‖q‖ / ‖Q‖ < 1 := by
      rw [div_lt_one hQpos]
      linarith
    linarith
  have hr32 : (32 : ℝ) ≤ r := by
    rw [show r = 16 * (d : ℝ) + 32 from rfl]
    exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (Nat.cast_nonneg d))
  have hzr : ‖z‖ < 2 * r := by linarith
  have hInRoom : q ∈ additiveInnerRoom θ₀ α₀ upper := by
    unfold additiveInnerRoom
    rw [Set.mem_ofPred_eq]
    exact ⟨hqθ, hs⟩
  have hratio : ∀ R' : ℝ, R' ≤ 64 * ‖Q‖ → ‖z‖ ^ d * R' < 128 * ‖q‖ := by
    intro R' hR'
    rw [hzn]
    have hnonneg : 0 ≤ ‖q‖ / ‖Q‖ := div_nonneg (norm_nonneg _) hQpos.le
    have hle : ‖q‖ / ‖Q‖ * R' ≤ ‖q‖ / ‖Q‖ * (64 * ‖Q‖) :=
      mul_le_mul_of_nonneg_left hR' hnonneg
    have heq : ‖q‖ / ‖Q‖ * (64 * ‖Q‖) = 64 * ‖q‖ := by
      calc ‖q‖ / ‖Q‖ * (64 * ‖Q‖)
          = 64 * (‖q‖ / ‖Q‖ * ‖Q‖) := by ring
        _ = 64 * ‖q‖ := by rw [div_mul_cancel₀ _ hQpos.ne']
    have h64 : 64 * ‖q‖ < 128 * ‖q‖ := by linarith
    exact lt_of_le_of_lt (hle.trans_eq heq) h64
  have V1 : InnerValid θ₀ α₀ upper d r R q z := by
    unfold InnerValid
    refine ⟨hInRoom, hqR, hzr, hratio R (by linarith)⟩
  have V8 : InnerValid θ₀ α₀ upper d r (8 * R) q z := by
    unfold InnerValid
    refine ⟨hInRoom, by linarith, hzr, hratio (8 * R) (by linarith)⟩
  have hthq : T.geometry.threshold < ‖q‖ := lt_of_lt_of_le hthθ (le_trans (by linarith) (Complex.re_le_norm q))
  set q₀ : ℝ := residualInnerModulus T θ₀ q R
  have hadm2 : ResidualInnerAdmissible T q q₀ (2 * R) := by
    have hmid := residualEntry_mid_admissible T hthq hqpos (by linarith) (by linarith : ‖q‖ < 2 * R)
    simpa [q₀, residualInnerModulus, houter] using hmid
  have hadm16 : ResidualInnerAdmissible T q q₀ (16 * R) :=
    residualEntry_adm_mono hadm2 (by linarith)
  have hq₀θ : T.geometry.threshold < q₀ := by
    unfold ResidualInnerAdmissible at hadm2
    exact hadm2.1
  have hq₀lt : q₀ < ‖q‖ := by
    unfold ResidualInnerAdmissible at hadm2
    exact hadm2.2.2.1
  have h4q₀ : 4 * q₀ < 2 * R := by
    unfold ResidualInnerAdmissible at hadm2
    exact hadm2.2.2.2
  have h4q₀16 : 4 * q₀ < 16 * R := by linarith
  have h4q16 : 4 * ‖q‖ < 16 * R := by linarith
  set y := additiveBComplexBounded C w
  set E := y.2.2.1
  set x1 := passagePointB S q Q q y u
  set x2 := residualInnerPoint S q z y u
  set aPass := x1.1.2.2
  set aInner := residualInnerAmplitudes S q z y
  have hu_norm : ‖u - (S.stateCenter : ℂ)‖ < A.formal.ordinaryRadius / 2 := by
    rw [Metric.mem_ball, dist_eq_norm] at hu
    simpa [residualStateRadius] using hu
  have h8ord : 8 * A.formal.ordinaryRadius < T.stateRadius :=
    lt_of_lt_of_le A.formal.ordinaryRoom (min_le_right _ _)
  have hstate : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius := by
    have : A.formal.ordinaryRadius / 2 < T.stateRadius := by
      linarith [A.formal.ordinaryRadius_positive]
    exact hu_norm.trans this
  have hstate4 : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius / 4 := by
    have : A.formal.ordinaryRadius / 2 < T.stateRadius / 4 := by
      linarith [T.stateRadius_positive]
    exact hu_norm.trans this
  have hI2 := residualInnerPoint_mem P hc' hcc Pc C upper R q₀ (2 * R) q z w u V1 hw hadm2
    (Or.inl le_rfl) hstate
  have hI16 := residualInnerPoint_mem P hc' hcc Pc C upper (8 * R) q₀ (16 * R) q z w u V8 hw
    hadm16 (Or.inl (le_of_eq (by ring))) hstate
  have hre2 : 0 < (q / 2).re := hI2.2.2.1
  have hE8 : ‖E‖ < A.formal.fastRadius / 8 := by
    simpa [E, y] using hI2.2.2.2.2
  have hEfast : ‖E‖ < T.fastRadius := by
    have h2fr : 2 * A.formal.fastRadius < T.fastRadius := A.formal.fastRoom
    have : A.formal.fastRadius / 8 < T.fastRadius := by
      linarith [A.formal.fastRadius_positive]
    exact hE8.trans this
  have hEle : ‖E‖ ≤ T.fastRadius / 2 := by
    have h2fr : 2 * A.formal.fastRadius < T.fastRadius := A.formal.fastRoom
    have : A.formal.fastRadius / 8 < T.fastRadius / 2 := by
      linarith [A.formal.fastRadius_positive]
    exact (hE8.trans this).le
  have hmem2 := hI2.1
  have hmem16 := hI16.1
  simp only [additiveBParameterDomain, Set.mem_ofPred_eq, residualInnerPoint] at hmem2 hmem16
  obtain ⟨hclock2, -, -, -⟩ := hmem2
  obtain ⟨hclock16, -, hbox16, -⟩ := hmem16
  have hpoly_pass : q ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
      T.geometry.tilt ‖q‖ (16 * R) upper :=
    residualEntry_in_polygon T.geometry upper hre hαpos.le hαt hs (norm_nonneg _) le_rfl
      (by linarith) (by linarith)
  have hinner_pass : q ∈ T.geometry.innerRoom upper ‖q‖ (16 * R) := by
    unfold AdditiveLateralGeometry.innerRoom
    rw [Set.mem_ofPred_eq]
    exact ⟨hpoly_pass, by linarith, by linarith⟩
  have hdom_pass : q ∈ T.geometry.domain upper ‖q‖ (16 * R) := by
    unfold AdditiveLateralGeometry.domain additiveExtendedPolygon
    exact Set.mem_union_left _ (Set.mem_union_left _ hpoly_pass)
  have hpoly_anchor : q ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
      T.geometry.tilt q₀ (2 * R) upper :=
    residualEntry_in_polygon T.geometry upper hre hαpos.le hαt hs
      (by linarith [T.geometry.threshold_large, hq₀θ])
      (le_of_lt hq₀lt) (by linarith) (by linarith)
  have hbox_pass : aPass ∈ radialProfileBox S.slow (complexify S.parameterCenter) T.profileRadius
      T.parameterRadius (16 * R) := by
    refine residualEntry_box_of_dominated S.slow (complexify S.parameterCenter) T.profileRadius
      T.parameterRadius (16 * R) aPass aInner ?_ ?_ ?_
    · intro i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · rw [residualEntry_weight_castSucc]
        rcases lt_or_ge (S.slow.exponent j) 0 with hlt | hge
        · have hnp : ¬ 0 < S.slow.exponent j := by linarith
          have hf : aPass (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) = y.2.1 j := by
            have hpp := residualEntry_pp_slow q Q q y u j
            rw [if_neg hnp] at hpp
            simpa only [aPass, x1] using hpp
          have hg : aInner (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) =
              y.2.1 j * Complex.exp (-(S.slow.exponent j : ℂ) * Complex.log 2) := by
            show residualInnerAmplitudes S q z y _ = _
            have hia := residualEntry_ia_slow q z y j
            rw [if_pos hlt] at hia
            exact hia.trans <| by
              apply congrArg (fun t : ℂ => y.2.1 j * Complex.exp t)
              ring
          rw [if_neg hnp, hf, hg, mul_one, mul_one, norm_mul]
          exact le_mul_of_one_le_right (norm_nonneg _)
            (residualEntry_one_le_norm_exp_log_two hlt)
        · have heq : aPass (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) =
              aInner (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) := by
            simpa [aPass, aInner, x1, z] using residualEntry_amp_eq hdC hq0 hQ0 y u j hge
              (by simpa using residualEntry_pos_cast S j hge)
          rw [heq]
      · rw [residualEntry_weight_last]
        have hneg1 : ¬ (0 : ℚ) < -1 := by norm_num
        rw [if_neg hneg1, mul_one, mul_one]
        have hf : aPass (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = y.1 := by
          simpa [aPass, x1] using residualEntry_pp_last q Q q y u
        have hg : aInner (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = 2 * y.1 := by
          simpa [aInner] using residualEntry_ia_last q z y
        rw [hf, hg, norm_mul]
        have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [h2]
        nlinarith [norm_nonneg y.1]
    · intro i
      have hf := residualEntry_pp_ord q Q q y u i
      have hg := residualEntry_ia_ord q z y i
      simpa [aPass, aInner, x1] using hf.trans hg.symm
    · simpa [aInner] using hbox16
  have hx1_dom : x1 ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper ‖q‖ (16 * R) := by
    unfold additiveBParameterDomain
    rw [Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [x1, passagePointB] using hinner_pass
    · simpa [x1, passagePointB] using hdom_pass
    · simpa [aPass] using hbox_pass
    · simpa [x1, passagePointB] using hstate
  have hposA : ∀ i : Fin (S.slow.count + 1), 0 < additiveSlowWeight S.slow i →
      aInner (Fin.castAdd S.ordinaryDimension i) =
        aPass (Fin.castAdd S.ordinaryDimension i) := by
    intro i hi
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · rw [residualEntry_weight_castSucc] at hi
      have heq := residualEntry_amp_eq hdC hq0 hQ0 y u j hi.le
        (by simpa using residualEntry_pos_cast S j hi.le)
      simpa [aPass, aInner, x1, z] using heq.symm
    · rw [residualEntry_weight_last] at hi
      norm_num at hi
  have hnegA : ∀ i : Fin (S.slow.count + 1), ¬ 0 < additiveSlowWeight S.slow i →
      aInner (Fin.castAdd S.ordinaryDimension i) *
          Complex.exp (-(additiveSlowWeight S.slow i : ℂ) * Complex.log (q / 2)) =
        aPass (Fin.castAdd S.ordinaryDimension i) *
          Complex.exp (-(additiveSlowWeight S.slow i : ℂ) * Complex.log q) := by
    intro i hi
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · rw [residualEntry_weight_castSucc] at hi ⊢
      rcases lt_or_ge (S.slow.exponent j) 0 with hlt | hge
      · have hnp : ¬ 0 < S.slow.exponent j := not_lt.mpr hlt.le
        have hinner : aInner (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) =
            y.2.1 j * Complex.exp (-(S.slow.exponent j : ℂ) * Complex.log 2) := by
          show residualInnerAmplitudes S q z y _ = _
          have hia := residualEntry_ia_slow q z y j
          rw [if_pos hlt] at hia
          exact hia.trans <| by
            apply congrArg (fun t : ℂ => y.2.1 j * Complex.exp t)
            ring
        have hpass : aPass (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) = y.2.1 j := by
          have hpp := residualEntry_pp_slow q Q q y u j
          rw [if_neg hnp] at hpp
          simpa only [aPass, x1] using hpp
        rw [hinner, hpass, residualEntry_exp_split hq0 (S.slow.exponent j)]
        ring
      · have he0 : S.slow.exponent j = 0 := le_antisymm (not_lt.mp hi) hge
        have heq := residualEntry_amp_eq hdC hq0 hQ0 y u j hge
          (by simpa using residualEntry_pos_cast S j hge)
        rw [show aPass (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) =
            aInner (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) by
              simpa [aPass, aInner, x1, z] using heq, he0]
        simp
    · rw [residualEntry_weight_last] at hi ⊢
      have hf : aPass (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = y.1 := by
        simpa [aPass, x1] using residualEntry_pp_last q Q q y u
      have hg : aInner (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = 2 * y.1 := by
        simpa [aInner] using residualEntry_ia_last q z y
      have hq2 : q / 2 ≠ 0 := div_ne_zero hq0 two_ne_zero
      have e1 : Complex.exp (-(((-1 : ℚ) : ℂ)) * Complex.log q) = q := by
        rw [show -(((-1 : ℚ) : ℂ)) * Complex.log q = Complex.log q by push_cast; ring]
        exact Complex.exp_log hq0
      have e2 : Complex.exp (-(((-1 : ℚ) : ℂ)) * Complex.log (q / 2)) = q / 2 := by
        rw [show -(((-1 : ℚ) : ℂ)) * Complex.log (q / 2) = Complex.log (q / 2) by push_cast; ring]
        exact Complex.exp_log hq2
      rw [hf, hg, e1, e2]
      ring
  have hordA : ∀ i : Fin S.ordinaryDimension,
      aInner (Fin.natAdd (S.slow.count + 1) i) = aPass (Fin.natAdd (S.slow.count + 1) i) := by
    intro i
    have hf := residualEntry_pp_ord q Q q y u i
    have hg := residualEntry_ia_ord q z y i
    simpa [aPass, aInner, x1] using hg.trans hf.symm
  have hprof := geometryProfiles_congr T.geometry S.slow upper hq₀θ h4q₀16 hthq h4q16
    (le_of_lt hq₀lt) hclock16 hinner_pass hre2 hre hposA hnegA
  have hmod := residual_moduli_congr T upper hq₀θ h4q₀16 hthq h4q16 (le_of_lt hq₀lt)
    hclock16 hinner_pass (by simpa [aInner] using hbox16) hbox_pass hprof hordA
  have hsummand_eq : (fun m : Fin S.left.count → ℕ =>
      (if kind then T.transformCoefficient upper ‖q‖ (16 * R) (Fin.append m n) x1
        else T.driftCoefficient upper ‖q‖ (16 * R) (Fin.append m n) x1) * fastMonomial E m) =
      (fun m : Fin S.left.count → ℕ =>
      (if kind then T.transformCoefficient upper q₀ (16 * R) (Fin.append m n) x2
        else T.driftCoefficient upper q₀ (16 * R) (Fin.append m n) x2) * fastMonomial E m) := by
    funext m
    congr 1
    have hboth := hmod (Fin.append m n) hstate q hdom_pass
    cases kind with
    | false => exact hboth.2.symm
    | true => exact hboth.1.symm
  have hsPass := T.right_tail_sum kind n upper ‖q‖ (16 * R) x1 E hthq h4q16 hx1_dom hEfast
  have hx2_16 : x2 ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q₀ (16 * R) := by
    simpa [x2, y] using hI16.1
  have hx2_2 : x2 ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q₀ (2 * R) := by
    simpa [x2, y] using hI2.1
  have hs16 := T.right_tail_sum kind n upper q₀ (16 * R) x2 E hq₀θ h4q₀16 hx2_16 hEfast
  have hs2 := T.right_tail_sum kind n upper q₀ (2 * R) x2 E hq₀θ h4q₀ hx2_2 hEfast
  have htail16 : T.rightTail kind n upper ‖q‖ (16 * R) x1 E =
      T.rightTail kind n upper q₀ (16 * R) x2 E :=
    hsPass.unique (hsummand_eq.symm ▸ hs16)
  have hsdiff := hs16.sub hs2
  have hterm : ∀ m : Fin S.left.count → ℕ,
      ‖(if kind then T.transformCoefficient upper q₀ (16 * R) (Fin.append m n) x2
          else T.driftCoefficient upper q₀ (16 * R) (Fin.append m n) x2) * fastMonomial E m -
        (if kind then T.transformCoefficient upper q₀ (2 * R) (Fin.append m n) x2
          else T.driftCoefficient upper q₀ (2 * R) (Fin.append m n) x2) * fastMonomial E m‖ ≤
        Real.exp (-(c * (2 * R))) * (M m * (T.fastRadius / 2) ^ additiveFastDegree m) := by
    intro m
    rw [← sub_mul, norm_mul]
    have hΔ : ‖(if kind then T.transformCoefficient upper q₀ (16 * R) (Fin.append m n) x2
        else T.driftCoefficient upper q₀ (16 * R) (Fin.append m n) x2) -
        (if kind then T.transformCoefficient upper q₀ (2 * R) (Fin.append m n) x2
          else T.driftCoefficient upper q₀ (2 * R) (Fin.append m n) x2)‖ ≤
        M m * Real.exp (-(c * (2 * R))) := by
      rw [norm_sub_rev]
      have hanc := hanchor upper q₀ (2 * R) (16 * R) (q / 2) q aInner u m hq₀θ h4q₀
        (by linarith) hclock2 hpoly_anchor (le_of_lt (by simpa [y] using hI2.2.2.2.1)) hbox16
        hstate4
      unfold AdditiveBTailRequest.index at hanc
      simpa only [residualCoefficientOf, aInner, x2, residualInnerPoint] using hanc
    have hmon : ‖fastMonomial E m‖ ≤ (T.fastRadius / 2) ^ additiveFastDegree m :=
      (residualEntry_norm_fastMonomial E m).trans (pow_le_pow_left₀ (norm_nonneg _) hEle _)
    have hMexp : 0 ≤ M m * Real.exp (-(c * (2 * R))) :=
      mul_nonneg (hM m) (Real.exp_nonneg _)
    calc ‖(if kind then T.transformCoefficient upper q₀ (16 * R) (Fin.append m n) x2
            else T.driftCoefficient upper q₀ (16 * R) (Fin.append m n) x2) -
          (if kind then T.transformCoefficient upper q₀ (2 * R) (Fin.append m n) x2
            else T.driftCoefficient upper q₀ (2 * R) (Fin.append m n) x2)‖ *
          ‖fastMonomial E m‖
        ≤ (M m * Real.exp (-(c * (2 * R)))) * ((T.fastRadius / 2) ^ additiveFastDegree m) :=
          mul_le_mul hΔ hmon (norm_nonneg _) hMexp
      _ = Real.exp (-(c * (2 * R))) * (M m * (T.fastRadius / 2) ^ additiveFastDegree m) := by ring
  have hseries : ‖T.rightTail kind n upper q₀ (16 * R) x2 E -
      T.rightTail kind n upper q₀ (2 * R) x2 E‖ ≤
      Real.exp (-(c * (2 * R))) * Ctail := by
    have hhas := hsum.hasSum.mul_left (Real.exp (-(c * (2 * R))))
    exact hsdiff.norm_le_of_bounded hhas hterm
  have hexp : Real.exp (-(c * (2 * R))) ≤ Real.exp (-((c / 4) * ‖Q‖)) := by
    apply Real.exp_le_exp.mpr
    have h8 : ‖Q‖ / 4 ≤ 2 * R := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h8 hc.le]
  have hbound : ‖T.rightTail kind n upper ‖q‖ (16 * R) x1 E -
      T.rightTail kind n upper q₀ (2 * R) x2 E‖ ≤
      (Ctail + 1) * Real.exp (-((c / 4) * ‖Q‖)) := by
    rw [htail16]
    calc ‖T.rightTail kind n upper q₀ (16 * R) x2 E -
          T.rightTail kind n upper q₀ (2 * R) x2 E‖
        ≤ Real.exp (-(c * (2 * R))) * Ctail := hseries
      _ = Ctail * Real.exp (-(c * (2 * R))) := by ring
      _ ≤ Ctail * Real.exp (-((c / 4) * ‖Q‖)) :=
          mul_le_mul_of_nonneg_left hexp hCtail0
      _ ≤ (Ctail + 1) * Real.exp (-((c / 4) * ‖Q‖)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
  rw [residualInnerEntry, houter]
  simpa [q₀, x1, x2, y, E, z] using hbound

end Hilbert16.AdditiveB
