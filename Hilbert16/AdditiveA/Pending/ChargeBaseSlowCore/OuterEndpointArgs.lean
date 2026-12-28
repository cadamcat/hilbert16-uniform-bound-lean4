import Hilbert16.AdditiveA.ChargeBaseDefs
import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.AdditiveA.PassageExistence
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveA.PassageRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.OuterArguments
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
/-! # The outer endpoint at the actual small arguments -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators


/-- The first small argument as a principal exponential. -/
lemma oea_zeta0_exp {d : ℕ} {q Q : ℂ} (hq : q ≠ 0) (hQ : Q ≠ 0) :
    chargeArguments d q Q 0 = Complex.exp ((Complex.log q - Complex.log Q) / d) := by
  simp only [chargeArguments, chargePower, Matrix.cons_val_zero]
  rw [Complex.cpow_def_of_ne_zero hq, Complex.cpow_def_of_ne_zero hQ, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma oea_zeta0_pow {d : ℕ} (hd : d ≠ 0) {q Q : ℂ} (hq : q ≠ 0) (hQ : Q ≠ 0) :
    chargeArguments d q Q 0 ^ d = q / Q := by
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [oea_zeta0_exp hq hQ, ← Complex.exp_nat_mul]
  have h : (d : ℂ) * ((Complex.log q - Complex.log Q) / d) = Complex.log q - Complex.log Q := by
    field_simp
  rw [h, Complex.exp_sub, Complex.exp_log hq, Complex.exp_log hQ]

lemma oea_zeta0_negpow {d : ℕ} {q Q : ℂ} (hq : q ≠ 0) (hQ : Q ≠ 0) (hd : d ≠ 0)
    {n : ℕ} {e : ℂ} (hn : (n : ℂ) = -e * d) :
    chargeArguments d q Q 0 ^ n = Complex.exp (e * (Complex.log Q - Complex.log q)) := by
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [oea_zeta0_exp hq hQ, ← Complex.exp_nat_mul, hn]
  congr 1
  field_simp
  ring

lemma oea_zeta1 (d : ℕ) (q Q : ℂ) :
    chargeArguments d q Q 1 = chargeArguments d q Q 0 * (Complex.log Q - Complex.log q) := by
  simp [chargeArguments]

lemma oea_pow_pred_mul {d : ℕ} (hd : d ≠ 0) (z L : ℂ) : z ^ (d - 1) * (z * L) = z ^ d * L := by
  rw [show z ^ (d - 1) * (z * L) = (z * z ^ (d - 1)) * L by ring, ← pow_succ',
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hd)]

lemma oea_negPower_cast (S : AdditiveASpec) (j : Fin S.slow.count) (hj : S.slow.exponent j < 0) :
    ((outerNegativePower S j : ℕ) : ℂ) =
      -((S.slow.exponent j : ℚ) : ℂ) * (additiveASlowDenominator S : ℂ) := by
  obtain ⟨k, hk⟩ := additiveASlowDenominator_dvd S j
  set e := S.slow.exponent j with he
  have hX : -e * (additiveASlowDenominator S : ℚ) = ((-(e.num) * (k : ℤ) : ℤ) : ℚ) := by
    rw [hk]
    push_cast
    have h := Rat.mul_den_eq_num e
    linear_combination (-(k : ℚ)) * h
  have hnum : e.num < 0 := Rat.num_neg.mpr hj
  have hnn : 0 ≤ -(e.num) * (k : ℤ) := by
    have : (0 : ℤ) ≤ k := by positivity
    nlinarith
  have hC := congrArg (fun q : ℚ => (q : ℂ)) hX
  push_cast at hC
  unfold outerNegativePower
  rw [hX, Rat.num_intCast, ← Int.cast_natCast, Int.toNat_of_nonneg hnn]
  push_cast
  exact hC.symm

/-- Real parts of arguments: the cosine bound used for arguments near `0`. -/
lemma oea_abs_arg_lt_of_cos {θ c : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) (hc : 0 ≤ c)
    (hcπ : c ≤ Real.pi) (h : Real.cos c < Real.cos θ) : |θ| < c := by
  by_contra hcon
  push_neg at hcon
  have hθπ : |θ| ≤ Real.pi := abs_le.mpr hθ
  have h1 : Real.cos |θ| ≤ Real.cos c := Real.cos_le_cos_of_nonneg_of_le_pi hc hθπ hcon
  rw [Real.cos_abs] at h1
  linarith

lemma oea_abs_arg_lt_of_near_one {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 64) :
    |Complex.arg z| < Real.pi / 3 := by
  have hre : 63 / 64 ≤ z.re := by
    have h1 : |(z - 1).re| ≤ ‖z - 1‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re, Complex.one_re] at h1
    linarith [abs_le.mp h1]
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hre
    norm_num at hre
  have hnorm_le : ‖z‖ ≤ 65 / 64 := by
    have := norm_le_norm_add_norm_sub' z 1
    simp only [norm_one] at this
    have h2 : ‖z‖ ≤ ‖z - 1‖ + 1 := by
      calc ‖z‖ = ‖(z - 1) + 1‖ := by ring_nf
        _ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = ‖z - 1‖ + 1 := by simp
    linarith
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hcos : Real.cos (Complex.arg z) = z.re / ‖z‖ := Complex.cos_arg hz0
  apply oea_abs_arg_lt_of_cos
  · exact ⟨by linarith [Complex.neg_pi_lt_arg z], Complex.arg_le_pi z⟩
  · positivity
  · linarith [Real.pi_pos]
  · rw [Real.cos_pi_div_three, hcos, lt_div_iff₀ hpos]
    nlinarith


/-- The argument of `Q / q` stays inside the cone of half-angle `2π/3`, from the inverse room. -/
lemma oea_abs_arg_sub_lt {Q q : ℂ} (hQre : 0 < Q.re) (hqre : 0 < q.re)
    (hQq : -(‖Q‖ * ‖q‖ / 2) < (Q * starRingEnd ℂ q).re) :
    |Complex.arg Q - Complex.arg q| < 2 * Real.pi / 3 := by
  have hQ : Q ≠ 0 := fun h => by simp [h] at hQre
  have hq : q ≠ 0 := fun h => by simp [h] at hqre
  have hA : |Complex.arg Q| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hQre)
  have hB : |Complex.arg q| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hqre)
  have hN : ‖Q‖ ≠ 0 := norm_ne_zero_iff.mpr hQ
  have hK : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hcos : Real.cos (Complex.arg Q - Complex.arg q) =
      (Q * starRingEnd ℂ q).re / (‖Q‖ * ‖q‖) := by
    rw [Real.cos_sub, Complex.cos_arg hQ, Complex.cos_arg hq, Complex.sin_arg, Complex.sin_arg]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    field_simp
    ring
  have hpos : 0 < ‖Q‖ * ‖q‖ := mul_pos (norm_pos_iff.mpr hQ) (norm_pos_iff.mpr hq)
  have hAb := abs_lt.mp hA
  have hBb := abs_lt.mp hB
  apply oea_abs_arg_lt_of_cos
  · exact ⟨by linarith, by linarith⟩
  · linarith [Real.pi_pos]
  · linarith [Real.pi_pos]
  · have h2 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    rw [h2, hcos, lt_div_iff₀ hpos]
    linarith

/-- Norm bound of the logarithmic term `(q/Q) (log Q - log q)` for `3 |q| < |Q|`. -/
lemma oea_uL_bound {q Q : ℂ} (hq : q ≠ 0) (hQre : 0 < Q.re) (hqre : 0 < q.re)
    (hK : 3 * ‖q‖ < ‖Q‖) :
    ‖q / Q * (Complex.log Q - Complex.log q)‖ ≤ 4 := by
  have hQ : Q ≠ 0 := fun h => by simp [h] at hQre
  have hK0 : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hN0 : 0 < ‖Q‖ := by linarith
  have hnq : ‖q / Q‖ = ‖q‖ / ‖Q‖ := norm_div _ _
  have hA : |Complex.arg Q| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hQre)
  have hB : |Complex.arg q| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hqre)
  have hAb := abs_lt.mp hA
  have hBb := abs_lt.mp hB
  have hLre : (Complex.log Q - Complex.log q).re = Real.log ‖Q‖ - Real.log ‖q‖ := by
    rw [Complex.sub_re, Complex.log_re, Complex.log_re]
  have hLim : |(Complex.log Q - Complex.log q).im| < Real.pi := by
    rw [Complex.sub_im, Complex.log_im, Complex.log_im, abs_lt]
    constructor <;> linarith
  have hnorm := Complex.norm_le_abs_re_add_abs_im (Complex.log Q - Complex.log q)
  have hlog_nonneg : 0 ≤ Real.log ‖Q‖ - Real.log ‖q‖ := by
    have := Real.log_le_log hK0 (by linarith : ‖q‖ ≤ ‖Q‖)
    linarith
  have hlogdiv : Real.log ‖Q‖ - Real.log ‖q‖ ≤ ‖Q‖ / ‖q‖ - 1 := by
    rw [← Real.log_div hN0.ne' hK0.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hN0 hK0)
  have hL : ‖Complex.log Q - Complex.log q‖ ≤ (‖Q‖ / ‖q‖ - 1) + Real.pi := by
    rw [hLre, abs_of_nonneg hlog_nonneg] at hnorm
    have : |(Complex.log Q - Complex.log q).im| ≤ Real.pi := hLim.le
    linarith
  have hx : ‖q‖ / ‖Q‖ ≤ 1 / 3 := by
    rw [div_le_iff₀ hN0]
    linarith
  have hx0 : 0 ≤ ‖q‖ / ‖Q‖ := by positivity
  rw [norm_mul, hnq]
  have hkey : ‖q‖ / ‖Q‖ * (‖Q‖ / ‖q‖ - 1) = 1 - ‖q‖ / ‖Q‖ := by
    field_simp
  have hpi := Real.pi_le_four
  calc ‖q‖ / ‖Q‖ * ‖Complex.log Q - Complex.log q‖
      ≤ ‖q‖ / ‖Q‖ * ((‖Q‖ / ‖q‖ - 1) + Real.pi) :=
        mul_le_mul_of_nonneg_left hL hx0
    _ = (1 - ‖q‖ / ‖Q‖) + ‖q‖ / ‖Q‖ * Real.pi := by rw [mul_add, hkey]
    _ ≤ 4 := by nlinarith

/-- Unit estimate: the endpoint unit `U = inverseAction (1, δ q/Q, 1 - δ (q/Q) L)` is close to `1`, and it
solves the unit equation. -/
lemma oea_unit_bound {d : ℕ} (hd : d ≠ 0) {q Q δ : ℂ} (hq : q ≠ 0) (hQre : 0 < Q.re)
    (hqre : 0 < q.re) (hK : 3 * ‖q‖ < ‖Q‖) (hδ : ‖δ‖ ≤ 1 / 2304) :
    ‖inverseAction (1, δ * chargeArguments d q Q 0 ^ d,
        1 - δ * chargeArguments d q Q 0 ^ (d - 1) * chargeArguments d q Q 1) - 1‖ ≤ 36 * ‖δ‖ ∧
    inverseAction (1, δ * chargeArguments d q Q 0 ^ d,
        1 - δ * chargeArguments d q Q 0 ^ (d - 1) * chargeArguments d q Q 1) +
      δ * (q / Q) * Complex.log (inverseAction (1, δ * chargeArguments d q Q 0 ^ d,
        1 - δ * chargeArguments d q Q 0 ^ (d - 1) * chargeArguments d q Q 1)) =
      1 - δ * (q / Q * (Complex.log Q - Complex.log q)) := by
  have hQ : Q ≠ 0 := fun h => by simp [h] at hQre
  have hK0 : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hN0 : 0 < ‖Q‖ := by linarith
  have hu : chargeArguments d q Q 0 ^ d = q / Q := oea_zeta0_pow hd hq hQ
  have hL1 : chargeArguments d q Q 0 ^ (d - 1) * chargeArguments d q Q 1 =
      q / Q * (Complex.log Q - Complex.log q) := by
    rw [oea_zeta1, oea_pow_pred_mul hd, hu]
  have hrw : 1 - δ * chargeArguments d q Q 0 ^ (d - 1) * chargeArguments d q Q 1 =
      1 - δ * (q / Q * (Complex.log Q - Complex.log q)) := by
    rw [← hL1]
    ring
  rw [hu, hrw]
  set L := Complex.log Q - Complex.log q with hLdef
  set δ' := δ * (q / Q) with hδ'
  set A' := 1 - δ * (q / Q * L) with hA'
  have huL : ‖q / Q * L‖ ≤ 4 := oea_uL_bound hq hQre hqre hK
  have hxu : ‖q / Q‖ ≤ 1 := by
    rw [norm_div]
    rw [div_le_one hN0]
    linarith
  have hδ'n : ‖δ'‖ ≤ ‖δ‖ := by
    rw [hδ', norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hxu
  have hA'1 : ‖A' - 1‖ ≤ 4 * ‖δ‖ := by
    rw [hA', sub_sub_cancel_left, norm_neg, norm_mul]
    calc ‖δ‖ * ‖q / Q * L‖ ≤ ‖δ‖ * 4 := mul_le_mul_of_nonneg_left huL (norm_nonneg _)
      _ = 4 * ‖δ‖ := by ring
  have hδ4 : 4 * ‖δ‖ ≤ 1 / 576 := by linarith
  have hA'n : ‖A'‖ ≤ 2 := by
    have := norm_le_norm_add_norm_sub' A' 1
    rw [norm_one] at this
    linarith [norm_sub_rev A' 1, hA'1]
  have hA'lo : 1 - 1 / 576 ≤ A'.re := by
    have h1 : |(A' - 1).re| ≤ ‖A' - 1‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re, Complex.one_re] at h1
    have := abs_le.mp h1
    linarith [this.1, this.2]
  have hmem : (1, δ', A') ∈ inverseActionRoom := by
    unfold inverseActionRoom
    simp only [Set.mem_setOf_eq, norm_one, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.one_im, mul_one, mul_zero, sub_zero]
    refine ⟨?_, ?_, ?_⟩
    · linarith [hδ'n, hδ]
    · have : 1 / 2 < ‖A'‖ := by
        have h := norm_sub_norm_le (1 : ℂ) A'
        rw [norm_one, norm_sub_rev (1 : ℂ) A'] at h
        linarith [hA'1, hδ4]
      linarith
    · linarith [norm_nonneg A']
  have hspec := inverseAction_spec.2 _ hmem
  have heq := hspec.1
  have hnear := hspec.2.1
  simp only [div_one, one_mul, mul_one] at heq hnear
  constructor
  · have h1 : ‖inverseAction (1, δ', A') - A'‖ ≤ 32 * ‖δ‖ := by
      have hn := hnear
      calc _ ≤ 16 * ‖δ'‖ * ‖A'‖ := hn
        _ ≤ 16 * ‖δ‖ * 2 := by
          apply mul_le_mul (by linarith) hA'n (norm_nonneg _) (by positivity)
        _ = 32 * ‖δ‖ := by ring
    have h2 : inverseAction (1, δ', A') - 1 = (inverseAction (1, δ', A') - A') + (A' - 1) := by
      ring
    rw [h2]
    calc _ ≤ ‖inverseAction (1, δ', A') - A'‖ + ‖A' - 1‖ := norm_add_le _ _
      _ ≤ 32 * ‖δ‖ + 4 * ‖δ‖ := add_le_add h1 hA'1
      _ = 36 * ‖δ‖ := by ring
  · simpa [hδ', hA'] using heq

/-- Logarithms of `Q U` and `Q U / q` for a unit `U` near `1` and a clock pair in the inverse room. -/
lemma oea_log_facts {q Q U : ℂ} (hq : q ≠ 0) (hQre : 0 < Q.re) (hqre : 0 < q.re)
    (hQq : -(‖Q‖ * ‖q‖ / 2) < (Q * starRingEnd ℂ q).re) (hU : ‖U - 1‖ ≤ 1 / 64) :
    Complex.log (Q * U) = Complex.log Q + Complex.log U ∧
      Complex.log (Q * U / q) = Complex.log Q + Complex.log U - Complex.log q := by
  have hQ : Q ≠ 0 := fun h => by simp [h] at hQre
  have hU0 : U ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg, norm_one] at hU
    norm_num at hU
  have hA : |Complex.arg Q| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hQre)
  have hB : |Complex.arg q| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hqre)
  have hUa : |Complex.arg U| < Real.pi / 3 := oea_abs_arg_lt_of_near_one hU
  have hΔ := oea_abs_arg_sub_lt hQre hqre hQq
  have hAb := abs_lt.mp hA
  have hBb := abs_lt.mp hB
  have hUb := abs_lt.mp hUa
  have hΔb := abs_lt.mp hΔ
  have hpi := Real.pi_pos
  have hsum : Complex.arg Q + Complex.arg U ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨by linarith, by linarith⟩
  have hlogQU : Complex.log (Q * U) = Complex.log Q + Complex.log U :=
    Complex.log_mul hQ hU0 hsum
  refine ⟨hlogQU, ?_⟩
  have harg : Complex.arg (Q * U) = Complex.arg Q + Complex.arg U := by
    rw [← Complex.log_im, hlogQU, Complex.add_im, Complex.log_im, Complex.log_im]
  have hne : Complex.arg q ≠ Real.pi := by
    intro h
    rw [h, abs_of_pos hpi] at hB
    linarith
  have hqinv : Complex.arg q⁻¹ = -Complex.arg q := by
    rw [Complex.arg_inv, if_neg hne]
  have hsum2 : Complex.arg (Q * U) + Complex.arg q⁻¹ ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [harg, hqinv]
    constructor <;> linarith
  have hlogq : Complex.log q⁻¹ = -Complex.log q := Complex.log_inv q (fun h => hne h)
  calc Complex.log (Q * U / q) = Complex.log (Q * U * q⁻¹) := by rw [div_eq_mul_inv]
    _ = Complex.log (Q * U) + Complex.log q⁻¹ :=
        Complex.log_mul (mul_ne_zero hQ hU0) (inv_ne_zero hq) hsum2
    _ = Complex.log Q + Complex.log U - Complex.log q := by rw [hlogQU, hlogq]; ring

/-- The inverse action at `(q, δ, Q)` equals `Q U` when `U` solves the unit equation. -/
lemma oea_W_eq {q Q δ U : ℂ} (hq : q ≠ 0) (hQ : Q ≠ 0)
    (hmem : (q, δ, Q) ∈ inverseActionRoom) (hU : ‖U - 1‖ ≤ 1 / 4)
    (hlog : Complex.log (Q * U / q) = Complex.log Q + Complex.log U - Complex.log q)
    (heq : U + δ * (q / Q) * Complex.log U = 1 - δ * (q / Q * (Complex.log Q - Complex.log q))) :
    inverseAction (q, δ, Q) = Q * U := by
  have hW : ‖Q * U - Q‖ ≤ ‖Q‖ / 4 := by
    have h1 : Q * U - Q = Q * (U - 1) := by ring
    rw [h1, norm_mul]
    calc ‖Q‖ * ‖U - 1‖ ≤ ‖Q‖ * (1 / 4) := mul_le_mul_of_nonneg_left hU (norm_nonneg _)
      _ = ‖Q‖ / 4 := by ring
  have hqQ : Q * (q / Q) = q := by field_simp
  have hsol : Q * U + δ * q * Complex.log (Q * U / q) = Q := by
    rw [hlog]
    linear_combination Q * heq - (δ * (Complex.log Q + Complex.log U - Complex.log q)) * hqQ
  exact ((inverseAction_spec.2 _ hmem).2.2 (Q * U) hW hsol).symm

/-- The lateral formal arguments at the passage point equal the outer formal arguments. -/
lemma oea_formal_eq (G : AdditiveLateralGeometry) (S : AdditiveASpec) (upper : Bool) (R : ℝ)
    {q Q : ℂ} (y : AdditiveABoundedPoint S) (W : ℂ) (hq : q ≠ 0) (hQ : Q ≠ 0)
    (hD : additiveASlowDenominator S ≠ 0)
    (hU : outerUnit S (chargeArguments (additiveASlowDenominator S) q Q) y ≠ 0)
    (hlogq : G.logarithm upper ‖q‖ R q = Complex.log q)
    (hlogW : G.logarithm upper ‖q‖ R W = Complex.log W)
    (hlogsplit : Complex.log W = Complex.log Q +
      Complex.log (outerUnit S (chargeArguments (additiveASlowDenominator S) q Q) y))
    (hW : W = Q * outerUnit S (chargeArguments (additiveASlowDenominator S) q Q) y) :
    lateralFormalArguments G S upper ‖q‖ R (passagePoint S (q, Q, y) W) =
      outerArguments S (chargeArguments (additiveASlowDenominator S) q Q) y := by
  have hζ0 : chargeArguments (additiveASlowDenominator S) q Q 0 ^ additiveASlowDenominator S =
      q / Q := oea_zeta0_pow hD hq hQ
  have hexpU : ∀ e : ℂ, Complex.exp (e * Complex.log
      (outerUnit S (chargeArguments (additiveASlowDenominator S) q Q) y)) =
      outerUnit S (chargeArguments (additiveASlowDenominator S) q Q) y ^ e := fun e => by
    rw [Complex.cpow_def_of_ne_zero hU, mul_comm]
  have hqlog : Complex.exp (Complex.log q - Complex.log Q) = q / Q := by
    rw [Complex.exp_sub, Complex.exp_log hq, Complex.exp_log hQ]
  have hslow : ∀ j : Fin S.slow.count,
      lateralSlowProfiles G S.slow upper ‖q‖ R (passagePoint S (q, Q, y) W) (Fin.castAdd 1 j) =
        y.2.1 j * outerUnit S (chargeArguments (additiveASlowDenominator S) q Q) y
          ^ ((S.slow.exponent j : ℚ) : ℂ) *
          (if S.slow.exponent j < 0 then
            chargeArguments (additiveASlowDenominator S) q Q 0 ^ outerNegativePower S j else 1) := by
    intro j
    have hne := S.slow.nonzero j
    simp only [lateralSlowProfiles, passagePoint, passageParameters, additiveSlowWeight,
      Fin.append_left]
    rw [hlogW, hlogsplit]
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hn := oea_negPower_cast S j hneg
      have hz := oea_zeta0_negpow hq hQ hD hn
      have hpos' : ¬ (0 < S.slow.exponent j) := not_lt.mpr hneg.le
      rw [hlogq]
      simp only [hneg, hpos', if_true, if_false]
      have h1 : Complex.exp (((S.slow.exponent j : ℚ) : ℂ) * (Complex.log Q +
          Complex.log (outerUnit S (chargeArguments (additiveASlowDenominator S) q Q) y) -
          Complex.log q)) =
          Complex.exp (((S.slow.exponent j : ℚ) : ℂ) * (Complex.log Q - Complex.log q)) *
          Complex.exp (((S.slow.exponent j : ℚ) : ℂ) * Complex.log
            (outerUnit S (chargeArguments (additiveASlowDenominator S) q Q) y)) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      rw [h1, hz, hexpU]
      ring
    · have hneg' : ¬ (S.slow.exponent j < 0) := not_lt.mpr hpos.le
      simp only [hpos, hneg', if_true, if_false]
      have h2 : Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log Q) *
          Complex.exp (((S.slow.exponent j : ℚ) : ℂ) * (Complex.log Q +
          Complex.log (outerUnit S (chargeArguments (additiveASlowDenominator S) q Q) y))) =
          Complex.exp (((S.slow.exponent j : ℚ) : ℂ) * Complex.log
            (outerUnit S (chargeArguments (additiveASlowDenominator S) q Q) y)) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      rw [← hexpU, mul_one, mul_assoc, h2]
  have hcorr : lateralSlowProfiles G S.slow upper ‖q‖ R (passagePoint S (q, Q, y) W)
      (Fin.last S.slow.count) = y.1 * chargeArguments (additiveASlowDenominator S) q Q 0 ^
        additiveASlowDenominator S / outerUnit S (chargeArguments (additiveASlowDenominator S) q Q) y := by
    simp only [lateralSlowProfiles, passagePoint, passageParameters, additiveSlowWeight]
    rw [show Fin.last S.slow.count = Fin.natAdd S.slow.count 0 from rfl]
    simp only [Fin.append_left, Fin.append_right]
    have hneg1 : ¬ ((0 : ℚ) < -1) := by norm_num
    simp only [hneg1, if_false]
    rw [hlogW, hlogq, hlogsplit]
    have h3 : Complex.exp (((-1 : ℚ) : ℂ) * (Complex.log Q +
        Complex.log (outerUnit S (chargeArguments (additiveASlowDenominator S) q Q) y) -
        Complex.log q)) = q / Q / outerUnit S (chargeArguments (additiveASlowDenominator S) q Q) y := by
      rw [show ((-1 : ℚ) : ℂ) * (Complex.log Q + Complex.log
          (outerUnit S (chargeArguments (additiveASlowDenominator S) q Q) y) - Complex.log q) =
          (Complex.log q - Complex.log Q) + (-Complex.log
          (outerUnit S (chargeArguments (additiveASlowDenominator S) q Q) y)) by push_cast; ring,
        Complex.exp_add, Complex.exp_neg, Complex.exp_log hU, hqlog]
      ring
    rw [h3, hζ0]
    ring
  have hord : ∀ m : Fin S.ordinaryDimension,
      (passagePoint S (q, Q, y) W).2.2 (Fin.natAdd (S.slow.count + 1) m) = y.2.2.2 m := by
    intro m
    simp only [passagePoint, passageParameters, Fin.append_right]
  funext i
  simp only [lateralFormalArguments, outerArguments]
  refine Fin.addCases (fun k => ?_) (fun m => ?_) i
  · rw [Fin.append_left, Fin.append_left]
    refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [hcorr, show Fin.last S.slow.count = Fin.natAdd S.slow.count 0 from rfl, Fin.append_right]
    · rw [show Fin.castSucc j = Fin.castAdd 1 j from rfl, Fin.append_left]
      exact hslow j
  · rw [Fin.append_right, Fin.append_right]
    exact hord m

/-- The margin of the obstacle inequality at a complex point of modulus `X`, real part `a`
and signed imaginary part `s` in the clock sector. -/
lemma oea_margin_real {a s X t o K : ℝ} (ha : 0 < a) (hs : -((t / 64) * a) < s)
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

/-- The sigma coordinate `(if upper then im else -im)` is `1`-Lipschitz for the norm. -/
lemma oea_sigma_sub_le (upper : Bool) (z w : ℂ) :
    |(if upper then z.im else -z.im) - (if upper then w.im else -w.im)| ≤ ‖z - w‖ := by
  have h := Complex.abs_im_le_norm (z - w)
  rw [Complex.sub_im] at h
  cases upper
  · show |-z.im - -w.im| ≤ ‖z - w‖
    rw [show -z.im - -w.im = -(z.im - w.im) by ring, abs_neg]
    exact h
  · show |z.im - w.im| ≤ ‖z - w‖
    exact h

/-- Padding is at most the tilt, from the radial room at the real point `R`. -/
lemma oea_padding_le_tilt (G : AdditiveLateralGeometry) (upper : Bool) {K R : ℝ}
    (hK : G.threshold < K) (hR : 4 * K < R) : G.padding ≤ G.tilt := by
  by_contra hcon
  push_neg at hcon
  have hK1 : 1 < K := lt_trans G.threshold_large hK
  have hR0 : 0 < R := by linarith
  have hmem : R ∈ Icc K R := ⟨by linarith, le_rfl⟩
  have hball := (G.radial_room upper K R R hK hR hmem).2
  have hc0 : 0 < G.tilt * R - G.obstacle * K := by
    have hK0 : 0 < K := by linarith
    have h1 : G.obstacle * K < G.tilt / 4 * R := by
      have : G.obstacle < G.tilt / 4 := G.obstacle_small
      calc G.obstacle * K < G.tilt / 4 * K := mul_lt_mul_of_pos_right this hK0
        _ ≤ G.tilt / 4 * R := mul_le_mul_of_nonneg_left (by linarith) (by linarith [G.tilt_positive])
    linarith [mul_pos G.tilt_positive hR0]
  set c := G.tilt * R - G.obstacle * K with hc
  set z : ℂ := ⟨R, if upper then -c else c⟩ with hz
  have hdist : z ∈ Metric.ball ((R : ℝ) : ℂ) (G.padding * |R|) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hzR : z - ((R : ℝ) : ℂ) = (((if upper then -c else c) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [z]
    rw [hzR, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR0]
    have hcR : c < G.padding * R := by
      have : c ≤ G.tilt * R := by nlinarith [G.obstacle_positive, hK1]
      have : G.tilt * R < G.padding * R := mul_lt_mul_of_pos_right hcon hR0
      linarith
    cases upper <;> simp [abs_neg, abs_of_pos hc0, hcR]
  have hz2 := hball hdist
  have hobs := hz2.2.2.2
  have hre : |z.re| = R := by simp [z, abs_of_pos hR0]
  have hσ : (if upper then z.im else -z.im) = -c := by
    cases upper <;> simp [z]
  rw [hre, hσ] at hobs
  linarith

/-- The inner clock lies in the lateral polygon of the outer moduli `2 N`, from the clock sector. -/
lemma oea_inner_polygon (factor slope obstacle tilt : ℝ) (upper : Bool) {q : ℂ} {K N : ℝ}
    (hfac : 8 < factor) (hslope : 2 < slope) (ht0 : 0 < tilt) (ht : tilt < 1 / 8)
    (ho : 0 < obstacle) (ho' : obstacle < tilt / 4) (hqre : 0 < q.re)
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
  have hmarg := oea_margin_real hqre hsec hX hK0 ht0 ht hoK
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

/-- Budget for the endpoint margin: the ball radius is paid for by the margin. -/
lemma oea_margin_budget {t N D : ℝ} (ht0 : 0 < t) (ht : t < 1 / 8) (hN : 0 < N) (hD0 : 0 ≤ D)
    (hD : D ≤ t * N / 30) : (1 + t) * (t / 2 * (N + D)) ≤ 5 / 8 * t * N - (1 + t) * D := by
  have h1 : t * D ≤ t * (t * N / 30) := mul_le_mul_of_nonneg_left hD ht0.le
  have h2 : t * N * t ≤ t * N / 8 := by nlinarith [mul_pos ht0 hN]
  nlinarith [mul_pos ht0 hN, mul_nonneg ht0.le hD0]

/-- The ball of radius `ρ` about the endpoint lies in the lateral polygon, when the margin of the
obstacle inequality at the endpoint pays for the radius. -/
lemma oea_ball_polygon (factor slope obstacle tilt ρ : ℝ) (upper : Bool) {K N : ℝ} {W : ℂ}
    (hfac : 8 < factor) (hslope : 2 < slope) (hN : 0 < N) (ht0 : 0 < tilt) (hρ : 0 ≤ ρ)
    (hWρ : ‖W‖ + ρ ≤ 2 * N)
    (hmarg : (1 + tilt) * ρ ≤ (if upper then W.im else -W.im) + tilt * |W.re| - obstacle * K) :
    Metric.ball W ρ ⊆ additivePolygon factor slope obstacle tilt K (2 * N) upper := by
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hzW : ‖z‖ ≤ ‖W‖ + ‖z - W‖ := by
    calc ‖z‖ = ‖W + (z - W)‖ := by ring_nf
      _ ≤ ‖W‖ + ‖z - W‖ := norm_add_le _ _
  have hzN : ‖z‖ < 2 * N := by linarith
  have hre1 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have him1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  have hσ := abs_le.mp (oea_sigma_sub_le upper z W)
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
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · have hD : 0 < factor * (2 * N) - |z.re| := by nlinarith
    have hD2 : 2 * (factor * (2 * N) - |z.re|) < slope * (factor * (2 * N) - |z.re|) := by
      nlinarith
    nlinarith
  · nlinarith

/-- The core fraction is at most `1 / 2000`. -/
lemma oea_core_le (S : AdditiveASpec) :
    additiveAChargeCoreFraction (additiveARoomData S) ≤ 1 / 2000 := by
  unfold additiveAChargeCoreFraction additiveAChargeFraction
  have h1 : passageFraction (additiveARoomData S) ≤ 1 / 2000 := by
    unfold passageFraction
    exact min_le_left _ _
  have h0 : 0 < passageFraction (additiveARoomData S) := passageFraction_pos _
  have hr : 1 ≤ 8 * additiveAChargeRadius (additiveARoomDenominator (additiveARoomData S)) := by
    unfold additiveAChargeRadius
    have := Nat.cast_nonneg (α := ℝ) (additiveARoomDenominator (additiveARoomData S))
    nlinarith
  have hpow : 1 ≤ (8 * additiveAChargeRadius (additiveARoomDenominator (additiveARoomData S))) ^
      (additiveARoomDenominator (additiveARoomData S) *
        (1 + additiveARoomExponentBound (additiveARoomData S))) := one_le_pow₀ hr
  calc passageFraction (additiveARoomData S) /
        (8 * additiveAChargeRadius (additiveARoomDenominator (additiveARoomData S))) ^
          (additiveARoomDenominator (additiveARoomData S) *
            (1 + additiveARoomExponentBound (additiveARoomData S)))
      ≤ passageFraction (additiveARoomData S) := div_le_self h0.le hpow
    _ ≤ 1 / 2000 := h1

/-- The exponent weight `2^e` of a slow profile is bounded by the core denominator power. -/
lemma oea_two_pow_le (S : AdditiveASpec) (j : Fin S.slow.count) :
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
        (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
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

/-- A small amplitude times a weight below the profile radius. -/
lemma oea_amp {c P A F t m s : ℝ} (hc : 0 < c) (hc2 : c ≤ 1 / 2000) (hP : 0 < P)
    (hPA : 8 * P < A) (ht : 0 < t) (hv : m < 7 / 4 * (c * min (min P F) t))
    (hm : 0 ≤ m) (hs : 0 ≤ s) (hcs : c * s ≤ 1 / 2000) : m * s < A := by
  have hmin : min (min P F) t ≤ P := le_trans (min_le_left _ _) (min_le_left _ _)
  have h1 : m ≤ 7 / 4 * c * P := by
    have := mul_le_mul_of_nonneg_left hmin hc.le
    nlinarith
  have h2 : m * s ≤ 7 / 4 * c * P * s := mul_le_mul_of_nonneg_right h1 hs
  have hA0 : 0 < A := by linarith
  have h3 : P * (c * s) ≤ A / 8 * (c * s) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hc.le hs)
  nlinarith

/-- The modulus of a complex number, as the sum of its real part squared and its sigma-imaginary part
squared. -/
lemma oea_sq_identity (upper : Bool) (z : ℂ) :
    z.re ^ 2 + (if upper then z.im else -z.im) ^ 2 = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  cases upper <;> simp <;> ring

/-- For a small real part, the sigma-imaginary part is at least half the modulus. -/
lemma oea_sigma_big {a s N t : ℝ} (ha : 0 < a) (hasmall : a ≤ t * N / 30) (ht0 : 0 < t)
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

/-- The norm of one passage profile slot: `ζ₀^{d|e|}`-type factor times the radial weight. -/
lemma oea_profile_norm (e : ℚ) (he : e ≠ 0) (Q : ℂ) (hQ : Q ≠ 0) :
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

/-- The radial profile box contains the passage parameters of a bounded point. -/
lemma oea_radial_box (S : AdditiveASpec) {Q δ : ℂ} (hQ : Q ≠ 0) (χ : ComplexSpace S.slow.count)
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
      rw [hval, hw, mul_assoc, norm_mul, oea_profile_norm _ (S.slow.nonzero j) Q hQ]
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

set_option maxHeartbeats 4000000 in
/-- At a clock pair of the wide clock room beyond the lateral threshold, the outer endpoint is `Q` times the
endpoint unit at the actual small arguments, its lateral logarithm at the moduli `‖q‖, 2 ‖Q‖` is
`log Q + log U'`, the lateral formal arguments there are the outer formal arguments, the endpoint is a working
point of the formal rooms, and `‖Q‖ / 2 ≤ ‖W‖`.
Proof sketch: `passagePath_geometry` at the output (resp. input) parameter gives `W` in the polygon on the principal
side and `(q, δ, Q) ∈ inverseActionRoom`; `Q · U'` solves the action equation (`log (Q U' / q) = log U' + log Q - log q`
by the argument bounds, `ζ₀^d = q / Q`, `ζ₀^{d-1} ζ₁ = (q/Q) (log Q - log q)`) and lies within `‖Q‖ / 4` of `Q`, so it is
`W` (uniqueness in `inverseAction_spec`). `lateral_logarithm_eq_log` at `W` and at `q`; `Complex.log (Q U') = log Q + log U'`
(`Complex.log_mul` with `|arg Q + arg U'| < π`). The profile identities: `exp (e (log W - log Q)) = U'^e`,
`exp (e (log Q - log q)) = ζ₀^{d|e|}` for `e < 0` (`chargePower`, `Complex.cpow_def`), `exp (-(log W - log q)) = ζ₀^d / U'`.
Working point: parameter domain (`q` in the inner room of `‖q‖`; amplitudes `‖χ‖ 2^E`, `‖δ‖` in the box of radius
`A.formal.profileRadius` at `2 ‖Q‖`), and the ball of radius `padding / 2 · ‖W‖` in the polygon (`padding ≤ tilt` from
`radial_room` at `w = R`, the distance from `W` to the obstacle line at least `(3/4) tilt ‖W‖`, the outer edges at
distance `≥ 8 ‖Q‖`). Source: `06-additive.tex:129–170,193–213,1079–1089`. -/
theorem outerEndpoint_arguments {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {θ₀ s₀ α₀ κ : ℝ}
    (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) (hs₀ : 1 ≤ s₀) (hα₀ : 0 < α₀)
    (hα₀t : α₀ ≤ L.geometry.tilt / 64) (hκ : 0 < κ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) (upper : Bool) :
    let d := additiveASlowDenominator S
    let room := additiveAChargeRoom C κ
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius))
    ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → ∀ w ∈ room,
      let y := additiveAComplexBoundedCLM C w
      let W := inverseAction (q, y.1, Q)
      let x := passagePoint S (q, Q, y) W
      W = Q * outerUnit S (chargeArguments d q Q) y ∧
        L.geometry.logarithm upper ‖q‖ (2 * ‖Q‖) W =
          Complex.log Q + Complex.log (outerUnit S (chargeArguments d q Q) y) ∧
        lateralFormalArguments L.geometry S upper ‖q‖ (2 * ‖Q‖) x =
          outerArguments S (chargeArguments d q Q) y ∧
        additiveAWorkingPoint L A.formal.profileRadius A.formal.parameterRadius upper ‖q‖
          (2 * ‖Q‖) x ∧
        ‖Q‖ / 2 ≤ ‖W‖ := by
  intro d room q Q hqQ w hw
  intro y W x
  have hw' : w ∈ additiveAChargeRoom C κ
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius)) := hw
  obtain ⟨hδr, hχr, -, hηr⟩ : ‖y.1‖ < 7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius)
      L.geometry.tilt) ∧ ‖y.2.1‖ < 7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius)
      L.geometry.tilt) ∧ ‖y.2.2.1‖ < 7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius)
      L.geometry.tilt) ∧ ‖y.2.2.2 - complexify S.parameterCenter‖ < 7 / 4 * (c' * P.parameterRadius) :=
    hw'.1
  obtain ⟨hqθ, hK3, hsl, hsecq, hsecQ⟩ : θ₀ < q.re ∧ 3 * ‖q‖ < ‖Q‖ ∧
      s₀ * Real.log ‖Q‖ < (Q - q).re ∧ -(α₀ * q.re) < (if upper then q.im else -q.im) ∧
      -(α₀ * Q.re) < (if upper then Q.im else -Q.im) := id hqQ
  have hθ1 : (1 : ℝ) ≤ θ₀ := by linarith [le_max_left 1 L.geometry.threshold]
  have hthr : L.geometry.threshold + 2 ≤ θ₀ :=
    le_trans (by linarith [le_max_right 1 L.geometry.threshold]) hθ₀
  have hqnorm : q.re ≤ ‖q‖ := Complex.re_le_norm q
  have hqre : 0 < q.re := by linarith
  have hthrq : L.geometry.threshold < ‖q‖ := by linarith
  have hlog1 : 0 ≤ Real.log ‖Q‖ := Real.log_nonneg (by linarith)
  have hQre : 0 < Q.re := by
    rw [Complex.sub_re] at hsl
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s₀) hlog1]
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hqre
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    simp at hQre
  have hK0 : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hN0 : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  have hd0 : additiveASlowDenominator S ≠ 0 := (additiveASlowDenominator_pos S).ne'
  have ht0 : 0 < L.geometry.tilt := L.geometry.tilt_positive
  have ht : L.geometry.tilt < 1 / 8 := L.geometry.tilt_small
  have htN : L.geometry.tilt * ‖Q‖ ≤ 1 / 8 * ‖Q‖ := mul_le_mul_of_nonneg_right ht.le (norm_nonneg Q)
  have hα8 : α₀ ≤ 1 / 8 := by linarith
  have hc2 : c' ≤ 1 / 2000 := le_trans hcc (oea_core_le S)
  have hPpos : 0 < P.profileRadius := P.profileRadius_positive
  have hPA : 8 * P.profileRadius < A.formal.profileRadius := P.profile_inside
  have hPparpos : 0 < P.parameterRadius := P.parameterRadius_positive
  have hPparA : 8 * P.parameterRadius < A.formal.parameterRadius := P.parameter_inside
  have hApos : 0 < A.formal.profileRadius := A.formal.profileRadius_positive
  -- the sector of the inner clock lies in the lateral polygon
  have hsec_q : -((L.geometry.tilt / 64) * q.re) < (if upper then q.im else -q.im) := by
    have := mul_le_mul_of_nonneg_right hα₀t hqre.le
    linarith
  have hpolyq := oea_inner_polygon L.geometry.factor L.geometry.slope L.geometry.obstacle
    L.geometry.tilt upper L.geometry.factor_large L.geometry.slope_large ht0 ht
    L.geometry.obstacle_positive L.geometry.obstacle_small hqre rfl hK3 hN0 hsec_q
  have hlogq := lateral_logarithm_eq_log L.geometry upper hthrq
    (by linarith : 4 * ‖q‖ < 2 * ‖Q‖) hpolyq (Or.inl hqre)
  -- the bounded amplitudes are small
  have hδ_small : ‖y.1‖ ≤ 7 * L.geometry.tilt / 8000 := by
    have hmin : min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt ≤
        L.geometry.tilt := min_le_right _ _
    have h1 := mul_le_mul_of_nonneg_left hmin hc'.le
    have h2 := mul_le_mul_of_nonneg_right hc2 ht0.le
    linarith
  have hδ2 : ‖y.1‖ ≤ 1 / 2304 := by linarith
  have hδ64 : ‖y.1‖ < 1 / 64 := by linarith
  -- the endpoint in the inverse room, and the endpoint unit
  have hmem : (q, y.1, Q) ∈ inverseActionRoom :=
    clockRoom_mem_inverseActionRoom hθ1 (by linarith) hα₀ hα8 hqQ hδ64
  have hQq : -(‖Q‖ * ‖q‖ / 2) < (Q * starRingEnd ℂ q).re := hmem.2.2
  obtain ⟨hU1, hUeq⟩ := oea_unit_bound hd0 hq0 hQre hqre hK3 hδ2
  set U := outerUnit S (chargeArguments d q Q) y with hUdef
  have hU1' : ‖U - 1‖ ≤ 36 * ‖y.1‖ := hU1
  have hUeq' : U + y.1 * (q / Q) * Complex.log U =
      1 - y.1 * (q / Q * (Complex.log Q - Complex.log q)) := hUeq
  have hUn : ‖U - 1‖ ≤ 1 / 64 := by linarith
  have hU14 : ‖U - 1‖ ≤ 1 / 4 := by linarith
  have hU0 : U ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg, norm_one] at hUn
    norm_num at hUn
  have hlogs := oea_log_facts hq0 hQre hqre hQq hUn
  have hWQ : W = Q * U := oea_W_eq hq0 hQ0 hmem hU14 hlogs.2 hUeq'
  have hlogsplit : Complex.log W = Complex.log Q + Complex.log U := by
    rw [hWQ]
    exact hlogs.1
  -- the endpoint is close to `Q`
  have hDbound : ‖W - Q‖ ≤ L.geometry.tilt * ‖Q‖ / 30 := by
    rw [hWQ, show Q * U - Q = Q * (U - 1) by ring, norm_mul]
    have h1 : ‖Q‖ * ‖U - 1‖ ≤ ‖Q‖ * (36 * ‖y.1‖) :=
      mul_le_mul_of_nonneg_left hU1' (norm_nonneg Q)
    have h2 : ‖Q‖ * (36 * ‖y.1‖) ≤ ‖Q‖ * (L.geometry.tilt / 30) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg Q)
      linarith
    nlinarith
  have hWup : ‖W‖ ≤ ‖Q‖ + L.geometry.tilt * ‖Q‖ / 30 := by
    have := norm_sub_norm_le W Q
    linarith
  have hWlow : ‖Q‖ - L.geometry.tilt * ‖Q‖ / 30 ≤ ‖W‖ := by
    have := norm_sub_norm_le Q W
    rw [norm_sub_rev Q W] at this
    linarith
  -- the margin of the obstacle inequality at `Q`, transported to `W`
  have hsQ : -((L.geometry.tilt / 64) * Q.re) < (if upper then Q.im else -Q.im) := by
    have := mul_le_mul_of_nonneg_right hα₀t hQre.le
    linarith
  have hXQ := oea_sq_identity upper Q
  have hoK : L.geometry.obstacle * ‖q‖ ≤ L.geometry.tilt / 4 * ‖Q‖ := by
    have h1 := mul_le_mul_of_nonneg_right L.geometry.obstacle_small.le hK0.le
    have h2 := mul_le_mul_of_nonneg_left (by linarith : ‖q‖ ≤ ‖Q‖)
      (by linarith [L.geometry.tilt_positive] : (0 : ℝ) ≤ L.geometry.tilt / 4)
    linarith
  have hmargQ := oea_margin_real hQre hsQ hXQ hN0 ht0 ht hoK
  have hσW := abs_le.mp (oea_sigma_sub_le upper W Q)
  have hreW := abs_le.mp (by
    have := Complex.abs_re_le_norm (W - Q)
    rwa [Complex.sub_re] at this : |W.re - Q.re| ≤ ‖W - Q‖)
  have hbudget := oea_margin_budget ht0 ht hN0 (norm_nonneg _) hDbound
  have hp := oea_padding_le_tilt L.geometry upper hthrq (by linarith : 4 * ‖q‖ < 2 * ‖Q‖)
  have hρ_le : L.geometry.padding / 2 * ‖W‖ ≤ L.geometry.tilt / 2 * (‖Q‖ + ‖W - Q‖) := by
    have h1 : L.geometry.padding / 2 * ‖W‖ ≤ L.geometry.tilt / 2 * ‖W‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have h2 : ‖W‖ ≤ ‖Q‖ + ‖W - Q‖ := by
      have := norm_sub_norm_le W Q
      linarith
    nlinarith [norm_nonneg W]
  have hmarg : (1 + L.geometry.tilt) * (L.geometry.padding / 2 * ‖W‖) ≤
      (if upper then W.im else -W.im) + L.geometry.tilt * |W.re| - L.geometry.obstacle * ‖q‖ := by
    have h1 : (1 + L.geometry.tilt) * (L.geometry.padding / 2 * ‖W‖) ≤
        (1 + L.geometry.tilt) * (L.geometry.tilt / 2 * (‖Q‖ + ‖W - Q‖)) :=
      mul_le_mul_of_nonneg_left hρ_le (by linarith)
    have h3 : L.geometry.tilt * (Q.re - ‖W - Q‖) ≤ L.geometry.tilt * |W.re| :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self W.re]) ht0.le
    nlinarith
  have hWρ : ‖W‖ + L.geometry.padding / 2 * ‖W‖ ≤ 2 * ‖Q‖ := by
    have hp16 : L.geometry.padding / 2 ≤ 1 / 16 := by linarith
    have h1 : L.geometry.padding / 2 * ‖W‖ ≤ 1 / 16 * ‖W‖ :=
      mul_le_mul_of_nonneg_right hp16 (norm_nonneg _)
    nlinarith
  have hρpos : 0 < L.geometry.padding / 2 * ‖W‖ := by
    have hW0 : 0 < ‖W‖ := by nlinarith
    exact mul_pos (by linarith [L.geometry.padding_positive]) hW0
  have hball := oea_ball_polygon L.geometry.factor L.geometry.slope L.geometry.obstacle
    L.geometry.tilt (L.geometry.padding / 2 * ‖W‖) upper L.geometry.factor_large
    L.geometry.slope_large hN0 ht0 hρpos.le hWρ hmarg
  have hWpoly : W ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
      L.geometry.tilt ‖q‖ (2 * ‖Q‖) upper := hball (Metric.mem_ball_self hρpos)
  -- the side condition of the lateral logarithm at `W`
  have hsideW : 0 < W.re ∨ 0 < (if upper then W.im else -W.im) := by
    by_cases hre : 0 < W.re
    · exact Or.inl hre
    · right
      have hre' : W.re ≤ 0 := not_lt.mp hre
      have ha_le : Q.re ≤ L.geometry.tilt * ‖Q‖ / 30 := by
        linarith [hreW.1, hDbound]
      have hs_big : ‖Q‖ / 2 ≤ (if upper then Q.im else -Q.im) :=
        oea_sigma_big hQre ha_le ht0 ht hN0 hsQ hXQ
      linarith [hσW.1, hDbound, htN]
  have hlogW' : L.geometry.logarithm upper ‖q‖ (2 * ‖Q‖) W = Complex.log W :=
    lateral_logarithm_eq_log L.geometry upper hthrq (by linarith : 4 * ‖q‖ < 2 * ‖Q‖) hWpoly
      hsideW
  -- the parameters are in the radial profile box
  have hcpow : c' * (8 * additiveAChargeRadius (additiveARoomDenominator (additiveARoomData S))) ^
      (additiveARoomDenominator (additiveARoomData S) *
        (1 + additiveARoomExponentBound (additiveARoomData S))) ≤ 1 / 2000 := by
    have hcc' : c' ≤ passageFraction (additiveARoomData S) /
        (8 * additiveAChargeRadius (additiveARoomDenominator (additiveARoomData S))) ^
          (additiveARoomDenominator (additiveARoomData S) *
            (1 + additiveARoomExponentBound (additiveARoomData S))) := hcc
    have hpow0 : 0 < (8 * additiveAChargeRadius (additiveARoomDenominator (additiveARoomData S))) ^
        (additiveARoomDenominator (additiveARoomData S) *
          (1 + additiveARoomExponentBound (additiveARoomData S))) := by
      apply pow_pos
      unfold additiveAChargeRadius
      positivity
    have h := (le_div_iff₀ hpow0).mp hcc'
    have hF : passageFraction (additiveARoomData S) ≤ 1 / 2000 := by
      unfold passageFraction
      exact min_le_left _ _
    linarith
  have hcs_pos : ∀ j : Fin S.slow.count, c' * (if 0 < S.slow.exponent j then
      (2 : ℝ) ^ ((S.slow.exponent j : ℚ) : ℝ) else 1) ≤ 1 / 2000 := by
    intro j
    by_cases hpos : 0 < S.slow.exponent j
    · simp only [hpos, if_true]
      calc c' * (2 : ℝ) ^ ((S.slow.exponent j : ℚ) : ℝ)
          ≤ c' * (8 * additiveAChargeRadius (additiveARoomDenominator (additiveARoomData S))) ^
            (additiveARoomDenominator (additiveARoomData S) *
              (1 + additiveARoomExponentBound (additiveARoomData S))) :=
            mul_le_mul_of_nonneg_left (oea_two_pow_le S j) hc'.le
        _ ≤ 1 / 2000 := hcpow
    · simp only [hpos, if_false]
      linarith
  have hs_nonneg : ∀ j : Fin S.slow.count, 0 ≤ (if 0 < S.slow.exponent j then
      (2 : ℝ) ^ ((S.slow.exponent j : ℚ) : ℝ) else 1) := by
    intro j
    split_ifs <;> positivity
  have hδA : ‖y.1‖ < A.formal.profileRadius := by
    have := oea_amp hc' hc2 hPpos hPA ht0 hδr (norm_nonneg _) zero_le_one
      (by linarith : c' * 1 ≤ 1 / 2000)
    simpa using this
  have hχA : ∀ j : Fin S.slow.count, ‖y.2.1 j‖ * (if 0 < S.slow.exponent j then
      (2 : ℝ) ^ ((S.slow.exponent j : ℚ) : ℝ) else 1) < A.formal.profileRadius := by
    intro j
    have hm : ‖y.2.1 j‖ < 7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius)
        L.geometry.tilt) := lt_of_le_of_lt (norm_le_pi_norm y.2.1 j) hχr
    exact oea_amp hc' hc2 hPpos hPA ht0 hm (norm_nonneg _) (hs_nonneg j) (hcs_pos j)
  have hηA : ‖y.2.2.2 - complexify S.parameterCenter‖ < A.formal.parameterRadius := by
    have h1 := mul_le_mul_of_nonneg_right hc2 hPparpos.le
    linarith
  have hrad := oea_radial_box S hQ0 y.2.1 y.2.2.2 A.formal.profileRadius
    A.formal.parameterRadius hApos hδA hχA hηA
  have hdom : x.2.1 ∈ L.geometry.domain upper ‖q‖ (2 * ‖Q‖) :=
    Or.inl (Or.inl hWpoly)
  have hinner : x.1 ∈ L.geometry.innerRoom upper ‖q‖ (2 * ‖Q‖) :=
    ⟨hpolyq, by show ‖q‖ / 2 < ‖q‖; linarith, by show ‖q‖ < 2 * ‖q‖; linarith⟩
  have hlogW2 : L.geometry.logarithm upper ‖q‖ (2 * ‖Q‖) W = Complex.log Q +
      Complex.log U := by
    rw [hlogW', hlogsplit]
  refine ⟨hWQ, hlogW2, ?_, ⟨⟨hinner, hdom, hrad⟩, hWpoly, hball⟩, ?_⟩
  · exact oea_formal_eq L.geometry S upper (2 * ‖Q‖) y W hq0 hQ0 hd0 hU0 hlogq hlogW'
      hlogsplit hWQ
  · linarith [hWlow, hDbound, htN]

end Hilbert16.AdditiveA
