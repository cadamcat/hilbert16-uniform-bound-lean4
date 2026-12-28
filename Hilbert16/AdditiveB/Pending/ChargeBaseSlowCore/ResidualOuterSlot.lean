import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveA.Pending.PrincipalLog
import Hilbert16.AdditiveB.ChargeBaseFlow
import Hilbert16.AdditiveB.ChargeCoreFraction
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.AdditiveB.ComplexPassage
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyMirror
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.OuterDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualInnerDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Terms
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
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Actual
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArray
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalBox
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPartial
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowWorkingPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBTailRequest
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Dimension
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Entry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Index
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # The fixed-left tails at the outer endpoint as outer series with a state slot -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom InnerValid chargeArguments chargePower inverseAction
  inverseActionRoom inverseAction_spec clockRoom_mem_inverseActionRoom lateral_logarithm_eq_log
  mem_additivePolygon_of_obstacle passage_sector sideIm complexAction)
open scoped BigOperators

private lemma ros_roomFraction_le (D : AdditiveBRoomData) :
    additiveBChargeRoomFraction D ≤ 1 / 4096 := by
  unfold additiveBChargeRoomFraction
  exact min_le_left _ _

private lemma ros_core_le (D : AdditiveBRoomData) :
    additiveBChargeCoreFraction D ≤ 1 / 4096 := by
  unfold additiveBChargeCoreFraction
  have hpow : 1 ≤ (8 * additiveBChargeRadius (additiveBRoomDenominator D)) ^
      (additiveBRoomDenominator D * (1 + additiveBRoomExponentBound D)) := by
    refine one_le_pow₀ ?_
    unfold additiveBChargeRadius
    have := Nat.cast_nonneg (α := ℝ) (additiveBRoomDenominator D)
    linarith
  calc additiveBChargeRoomFraction D / _ ≤ additiveBChargeRoomFraction D :=
        div_le_self (additiveBChargeRoomFraction_pos D).le hpow
    _ ≤ 1 / 4096 := ros_roomFraction_le D

private lemma ros_zeta0_exp {d : ℕ} {q Q : ℂ} (hq : q ≠ 0) (hQ : Q ≠ 0) :
    chargeArguments d q Q 0 = Complex.exp ((Complex.log q - Complex.log Q) / d) := by
  simp only [chargeArguments, chargePower, Matrix.cons_val_zero]
  rw [Complex.cpow_def_of_ne_zero hq, Complex.cpow_def_of_ne_zero hQ, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma ros_zeta0_pow {d : ℕ} (hd : d ≠ 0) {q Q : ℂ} (hq : q ≠ 0) (hQ : Q ≠ 0) :
    chargeArguments d q Q 0 ^ d = q / Q := by
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [ros_zeta0_exp hq hQ, ← Complex.exp_nat_mul]
  have h : (d : ℂ) * ((Complex.log q - Complex.log Q) / d) = Complex.log q - Complex.log Q := by
    field_simp
  rw [h, Complex.exp_sub, Complex.exp_log hq, Complex.exp_log hQ]

private lemma ros_zeta0_negpow {d : ℕ} {q Q : ℂ} (hq : q ≠ 0) (hQ : Q ≠ 0) (hd : d ≠ 0)
    {n : ℕ} {e : ℂ} (hn : (n : ℂ) = -e * d) :
    chargeArguments d q Q 0 ^ n = Complex.exp (e * (Complex.log Q - Complex.log q)) := by
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [ros_zeta0_exp hq hQ, ← Complex.exp_nat_mul, hn]
  congr 1
  field_simp
  ring

private lemma ros_zeta1 (d : ℕ) (q Q : ℂ) :
    chargeArguments d q Q 1 = chargeArguments d q Q 0 * (Complex.log Q - Complex.log q) := by
  simp [chargeArguments]

private lemma ros_pow_pred_mul {d : ℕ} (hd : d ≠ 0) (z L : ℂ) :
    z ^ (d - 1) * (z * L) = z ^ d * L := by
  rw [show z ^ (d - 1) * (z * L) = (z * z ^ (d - 1)) * L by ring, ← pow_succ',
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hd)]

private lemma ros_den_dvd_slow (S : AdditiveBSpec) (j : Fin S.slow.count) :
    (S.slow.exponent j).den ∣ additiveBDenominator S := by
  unfold additiveBDenominator
  exact dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _) _

private lemma ros_den_dvd_right (S : AdditiveBSpec) (j : Fin S.right.count) :
    (S.rightPower j).den ∣ additiveBDenominator S := by
  unfold additiveBDenominator
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _

private lemma ros_negPower_cast (S : AdditiveBSpec) (j : Fin S.slow.count)
    (hj : S.slow.exponent j < 0) :
    ((residualNegativePower S j : ℕ) : ℂ) =
      -((S.slow.exponent j : ℚ) : ℂ) * (additiveBDenominator S : ℂ) := by
  obtain ⟨k, hk⟩ := ros_den_dvd_slow S j
  set e := S.slow.exponent j with he
  have hX : -e * (additiveBDenominator S : ℚ) = ((-(e.num) * (k : ℤ) : ℤ) : ℚ) := by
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
  unfold residualNegativePower
  rw [hX, Rat.num_intCast, ← Int.cast_natCast, Int.toNat_of_nonneg hnn]
  push_cast
  exact hC.symm

private lemma ros_abs_arg_lt_of_cos {θ c : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) (hc : 0 ≤ c)
    (hcπ : c ≤ Real.pi) (h : Real.cos c < Real.cos θ) : |θ| < c := by
  by_contra hcon
  push_neg at hcon
  have hθπ : |θ| ≤ Real.pi := abs_le.mpr hθ
  have h1 : Real.cos |θ| ≤ Real.cos c := Real.cos_le_cos_of_nonneg_of_le_pi hc hθπ hcon
  rw [Real.cos_abs] at h1
  linarith

private lemma ros_abs_arg_lt_of_near_one {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 64) :
    |Complex.arg z| < Real.pi / 3 := by
  have hre : 63 / 64 ≤ z.re := by
    have h1 : |(z - 1).re| ≤ ‖z - 1‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re, Complex.one_re] at h1
    linarith [abs_le.mp h1]
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hre
    norm_num at hre
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hcos : Real.cos (Complex.arg z) = z.re / ‖z‖ := Complex.cos_arg hz0
  apply ros_abs_arg_lt_of_cos
  · exact ⟨by linarith [Complex.neg_pi_lt_arg z], Complex.arg_le_pi z⟩
  · positivity
  · linarith [Real.pi_pos]
  · rw [Real.cos_pi_div_three, hcos, lt_div_iff₀ hpos]
    have hzn : ‖z‖ ≤ 65 / 64 := by
      calc ‖z‖ = ‖(z - 1) + 1‖ := congrArg norm (sub_add_cancel z (1 : ℂ)).symm
        _ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = ‖z - 1‖ + 1 := by rw [norm_one]
        _ ≤ 65 / 64 := by linarith
    nlinarith [hre, hzn]

private lemma ros_abs_arg_sub_lt {Q q : ℂ} (hQre : 0 < Q.re) (hqre : 0 < q.re)
    (hQq : -(‖Q‖ * ‖q‖ / 2) < (Q * starRingEnd ℂ q).re) :
    |Complex.arg Q - Complex.arg q| < 2 * Real.pi / 3 := by
  have hQ : Q ≠ 0 := fun h => by simp [h] at hQre
  have hq : q ≠ 0 := fun h => by simp [h] at hqre
  have hA : |Complex.arg Q| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hQre)
  have hB : |Complex.arg q| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hqre)
  have hcos : Real.cos (Complex.arg Q - Complex.arg q) =
      (Q * starRingEnd ℂ q).re / (‖Q‖ * ‖q‖) := by
    rw [Real.cos_sub, Complex.cos_arg hQ, Complex.cos_arg hq, Complex.sin_arg, Complex.sin_arg]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    field_simp
    ring
  have hpos : 0 < ‖Q‖ * ‖q‖ := mul_pos (norm_pos_iff.mpr hQ) (norm_pos_iff.mpr hq)
  have hAb := abs_lt.mp hA
  have hBb := abs_lt.mp hB
  apply ros_abs_arg_lt_of_cos
  · exact ⟨by linarith, by linarith⟩
  · linarith [Real.pi_pos]
  · linarith [Real.pi_pos]
  · have h2 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    rw [h2, hcos, lt_div_iff₀ hpos]
    linarith

private lemma ros_uL_bound {q Q : ℂ} (hq : q ≠ 0) (hQre : 0 < Q.re) (hqre : 0 < q.re)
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
  have hx0 : 0 ≤ ‖q‖ / ‖Q‖ := by positivity
  rw [norm_mul, hnq]
  have hkey : ‖q‖ / ‖Q‖ * (‖Q‖ / ‖q‖ - 1) = 1 - ‖q‖ / ‖Q‖ := by
    field_simp
  have hpi := Real.pi_le_four
  have hx : ‖q‖ / ‖Q‖ ≤ 1 / 3 := by
    rw [div_le_iff₀ hN0]
    linarith
  calc ‖q‖ / ‖Q‖ * ‖Complex.log Q - Complex.log q‖
      ≤ ‖q‖ / ‖Q‖ * ((‖Q‖ / ‖q‖ - 1) + Real.pi) :=
        mul_le_mul_of_nonneg_left hL hx0
    _ = (1 - ‖q‖ / ‖Q‖) + ‖q‖ / ‖Q‖ * Real.pi := by rw [mul_add, hkey]
    _ ≤ 4 := by nlinarith

private lemma ros_unit_bound {d : ℕ} (hd : d ≠ 0) {q Q δ : ℂ} (hq : q ≠ 0) (hQre : 0 < Q.re)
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
  have hu : chargeArguments d q Q 0 ^ d = q / Q := ros_zeta0_pow hd hq hQ
  have hL1 : chargeArguments d q Q 0 ^ (d - 1) * chargeArguments d q Q 1 =
      q / Q * (Complex.log Q - Complex.log q) := by
    rw [ros_zeta1, ros_pow_pred_mul hd, hu]
  have hrw : 1 - δ * chargeArguments d q Q 0 ^ (d - 1) * chargeArguments d q Q 1 =
      1 - δ * (q / Q * (Complex.log Q - Complex.log q)) := by
    rw [← hL1]
    ring
  rw [hu, hrw]
  set L := Complex.log Q - Complex.log q with hLdef
  set δ' := δ * (q / Q) with hδ'
  set A' := 1 - δ * (q / Q * L) with hA'
  have huL : ‖q / Q * L‖ ≤ 4 := ros_uL_bound hq hQre hqre hK
  have hxu : ‖q / Q‖ ≤ 1 := by
    rw [norm_div, div_le_one hN0]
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
    · have hreA : (575 : ℝ) / 576 ≤ A'.re := by
        have h := (Complex.abs_re_le_norm (A' - 1)).trans (hA'1.trans hδ4)
        have hbnd := abs_le.mp h
        simp only [Complex.sub_re, Complex.one_re] at hbnd
        linarith
      have hnA : ‖A'‖ ≤ (577 : ℝ) / 576 := by
        have hsum : (1 : ℂ) + (A' - 1) = A' := by
          rw [add_comm]
          exact sub_add_cancel _ _
        calc ‖A'‖ = ‖(1 : ℂ) + (A' - 1)‖ := by rw [hsum]
          _ ≤ ‖(1 : ℂ)‖ + ‖A' - 1‖ := norm_add_le _ _
          _ = 1 + ‖A' - 1‖ := by rw [norm_one]
          _ ≤ 1 + 1 / 576 := by linarith [hA'1, hδ4]
          _ = (577 : ℝ) / 576 := by norm_num
      have hnn : (0 : ℝ) ≤ ‖A'‖ := norm_nonneg _
      nlinarith [hreA, hnA, hnn]
  have hspec := inverseAction_spec.2 _ hmem
  have heq := hspec.1
  have hnear := hspec.2.1
  simp only [div_one, one_mul, mul_one] at heq hnear
  constructor
  · have h1 : ‖inverseAction (1, δ', A') - A'‖ ≤ 32 * ‖δ‖ := by
      calc _ ≤ 16 * ‖δ'‖ * ‖A'‖ := hnear
        _ ≤ 16 * ‖δ‖ * 2 := by
          apply mul_le_mul (by linarith) hA'n (norm_nonneg _) (by positivity)
        _ = 32 * ‖δ‖ := by ring
    have h2 : inverseAction (1, δ', A') - 1 =
        (inverseAction (1, δ', A') - A') + (A' - 1) := by ring
    rw [h2]
    calc _ ≤ ‖inverseAction (1, δ', A') - A'‖ + ‖A' - 1‖ := norm_add_le _ _
      _ ≤ 32 * ‖δ‖ + 4 * ‖δ‖ := add_le_add h1 hA'1
      _ = 36 * ‖δ‖ := by ring
  · simpa [hδ', hA'] using heq

private lemma ros_log_facts {q Q U : ℂ} (hq : q ≠ 0) (hQre : 0 < Q.re) (hqre : 0 < q.re)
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
  have hUa : |Complex.arg U| < Real.pi / 3 := ros_abs_arg_lt_of_near_one hU
  have hΔ := ros_abs_arg_sub_lt hQre hqre hQq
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

private lemma ros_W_eq {q Q δ U : ℂ} (hq : q ≠ 0) (hQ : Q ≠ 0)
    (hmem : (q, δ, Q) ∈ inverseActionRoom) (hU : ‖U - 1‖ ≤ 1 / 4)
    (hlog : Complex.log (Q * U / q) = Complex.log Q + Complex.log U - Complex.log q)
    (heq : U + δ * (q / Q) * Complex.log U =
      1 - δ * (q / Q * (Complex.log Q - Complex.log q))) :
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

private lemma ros_margin_real {a s X t o K : ℝ} (ha : 0 < a) (hs : -((t / 64) * a) < s)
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

private lemma ros_sigma_sub_le (upper : Bool) (z w : ℂ) :
    |(if upper then z.im else -z.im) - (if upper then w.im else -w.im)| ≤ ‖z - w‖ := by
  have h := Complex.abs_im_le_norm (z - w)
  rw [Complex.sub_im] at h
  cases upper
  · show |-z.im - -w.im| ≤ ‖z - w‖
    rw [show -z.im - -w.im = -(z.im - w.im) by ring, abs_neg]
    exact h
  · show |z.im - w.im| ≤ ‖z - w‖
    exact h

private lemma ros_padding_le_tilt (G : AdditiveLateralGeometry) (upper : Bool) {K R : ℝ}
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

private lemma ros_inner_polygon (factor slope obstacle tilt : ℝ) (upper : Bool) {q : ℂ} {K N : ℝ}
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
  have hmarg := ros_margin_real hqre hsec hX hK0 ht0 ht hoK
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

private lemma ros_margin_budget {t N D : ℝ} (ht0 : 0 < t) (ht : t < 1 / 8) (hN : 0 < N)
    (hD0 : 0 ≤ D) (hD : D ≤ t * N / 30) :
    (1 + t) * (t / 2 * (N + D)) ≤ 5 / 8 * t * N - (1 + t) * D := by
  have h1 : t * D ≤ t * (t * N / 30) := mul_le_mul_of_nonneg_left hD ht0.le
  have h2 : t * N * t ≤ t * N / 8 := by nlinarith [mul_pos ht0 hN]
  nlinarith [mul_pos ht0 hN, mul_nonneg ht0.le hD0]

private lemma ros_ball_polygon (factor slope obstacle tilt ρ : ℝ) (upper : Bool) {K N : ℝ} {W : ℂ}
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
  have hσ := abs_le.mp (ros_sigma_sub_le upper z W)
  have hWre : |W.re| - |z.re| ≤ ‖z - W‖ := by
    have h := abs_sub_abs_le_abs_sub W.re z.re
    have h' := Complex.abs_re_le_norm (z - W)
    rw [Complex.sub_re] at h'
    linarith [abs_sub_comm W.re z.re]
  have h5 : tilt * |W.re| - tilt * |z.re| ≤ tilt * ‖z - W‖ := by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left hWre ht0.le
  have h6 : (1 + tilt) * ‖z - W‖ < (1 + tilt) * ρ := mul_lt_mul_of_pos_left hz (by linarith)
  have hfacN : 2 * N < factor * (2 * N) := by nlinarith [hfac, hN]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have habs := abs_le.mp hre1
    linarith [hfacN, hzN, habs.1]
  · have habs := abs_le.mp hre1
    linarith [hfacN, hzN, habs.2]
  · have hD : 0 < factor * (2 * N) - |z.re| := by nlinarith
    have hD2 : 2 * (factor * (2 * N) - |z.re|) < slope * (factor * (2 * N) - |z.re|) := by
      nlinarith
    nlinarith
  · nlinarith

private lemma ros_sq_identity (upper : Bool) (z : ℂ) :
    z.re ^ 2 + (if upper then z.im else -z.im) ^ 2 = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  cases upper <;> simp <;> ring

private lemma ros_sigma_big {a s N t : ℝ} (ha : 0 < a) (hasmall : a ≤ t * N / 30) (ht0 : 0 < t)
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

private lemma ros_endpoint_remainder {K p x w : ℝ} {J : ℕ} (hK : 0 < K) (hp : 0 < p)
    (hpK : p ≤ 1 / (4 * K)) (hx : 1 < x) (hxw : x ≤ 2 * w) (hJup : (J : ℝ) ≤ p * x)
    (hJlow : p * x ≤ 2 * (J : ℝ)) :
    K ^ (J + 1) * (J.factorial : ℝ) * (w ^ J)⁻¹ ≤
      K * Real.exp (-(Real.log 2 * p / 2 * x)) := by
  have hw0 : 0 < w := by linarith
  have hfac : (J.factorial : ℝ) ≤ (J : ℝ) ^ J := by exact_mod_cast Nat.factorial_le_pow J
  have hJw : (J : ℝ) / w ≤ 2 * p := by
    rw [div_le_iff₀ hw0]
    have : p * x ≤ p * (2 * w) := mul_le_mul_of_nonneg_left hxw hp.le
    linarith
  have hpK' : p * (4 * K) ≤ 1 := (le_div_iff₀ (by linarith)).mp hpK
  have h2pK : 2 * p * K ≤ 1 / 2 := by linarith
  have hA : K ^ (J + 1) * (J.factorial : ℝ) * (w ^ J)⁻¹ ≤ K ^ (J + 1) * (2 * p) ^ J := by
    calc K ^ (J + 1) * (J.factorial : ℝ) * (w ^ J)⁻¹
        ≤ K ^ (J + 1) * (J : ℝ) ^ J * (w ^ J)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (pow_nonneg hK.le _))
            (inv_nonneg.mpr (pow_nonneg hw0.le _))
      _ = K ^ (J + 1) * ((J : ℝ) / w) ^ J := by rw [div_pow]; ring
      _ ≤ K ^ (J + 1) * (2 * p) ^ J :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hw0.le) hJw J)
            (pow_nonneg hK.le _)
  have hB : K ^ (J + 1) * (2 * p) ^ J = K * (2 * p * K) ^ J := by ring
  have hC : (2 * p * K) ^ J ≤ (1 / 2 : ℝ) ^ J :=
    pow_le_pow_left₀ (mul_pos (mul_pos two_pos hp) hK).le h2pK J
  have hD : (1 / 2 : ℝ) ^ J ≤ Real.exp (-(Real.log 2 * p / 2 * x)) := by
    have hl2 : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log two_pos]
      norm_num
    rw [← hl2, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have : Real.log 2 * (p * x / 2) ≤ Real.log 2 * J :=
      mul_le_mul_of_nonneg_left (by linarith) hl0
    linarith
  calc K ^ (J + 1) * (J.factorial : ℝ) * (w ^ J)⁻¹ ≤ K ^ (J + 1) * (2 * p) ^ J := hA
    _ = K * (2 * p * K) ^ J := hB
    _ ≤ K * (1 / 2 : ℝ) ^ J := mul_le_mul_of_nonneg_left hC hK.le
    _ ≤ K * Real.exp (-(Real.log 2 * p / 2 * x)) := mul_le_mul_of_nonneg_left hD hK.le

private lemma ros_abs_log_le {t x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2)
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

private lemma ros_norm_cpow_le {z : ℂ} {x E e : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2)
    (h1 : 1 - x ≤ ‖z‖) (h2 : ‖z‖ ≤ 1 + x) (he : |e| ≤ E) :
    ‖z ^ (e : ℂ)‖ ≤ Real.exp (2 * x * E) := by
  rw [Complex.norm_cpow_real, Real.rpow_def_of_pos (by linarith)]
  apply Real.exp_le_exp.2
  have hlog := ros_abs_log_le hx0 hx h1 h2
  have h3 : |Real.log ‖z‖| * |e| ≤ 2 * x * E :=
    mul_le_mul hlog he (abs_nonneg _) (by linarith)
  calc Real.log ‖z‖ * e ≤ |Real.log ‖z‖ * e| := le_abs_self _
    _ = |Real.log ‖z‖| * |e| := abs_mul _ _
    _ ≤ 2 * x * E := h3

private lemma ros_neg_power_le (q : ℚ) (d E : ℕ) (hdvd : q.den ∣ d)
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

private lemma ros_coord {n : ℕ} (j : Fin n) {x : Fin n → ℂ} :
    AnalyticAt ℂ (fun v : Fin n → ℂ => v j) x :=
  (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt x

private lemma ros_exp_le_two {t : ℝ} (ht : t ≤ 1 / 2) : Real.exp t ≤ 2 := by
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

private lemma ros_small (c m R : ℝ) (d E : ℕ) (hc : 0 < c) (hm8 : m ≤ 1 / 8) (hR : 2 ≤ R)
    (hd : 1 ≤ d) (hcore : c * R ^ (d * (1 + E)) ≤ 1 / 4096) {y1 : ℝ}
    (hy : y1 < 7 / 4 * (c * m)) :
    y1 * R ^ d < 7 / 131072 ∧ y1 * R ^ d * E ≤ 7 / 131072 := by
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
  have hKd1 : c * R ^ d ≤ 1 / 4096 := by
    have : c * R ^ d ≤ c * R ^ d * R ^ (d * E) := le_mul_of_one_le_right hKd0 hT1
    linarith
  have hKdE : c * R ^ d * E ≤ 1 / 4096 := by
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

private lemma ros_mem_room {a b : ℂ} (ha : ‖a‖ < 1 / 64) (hb : ‖b‖ < 1 / 2) :
    ((1 : ℂ), a, 1 - b) ∈ inverseActionRoom := by
  show ‖a‖ < 1 / 64 ∧ ‖(1 : ℂ)‖ / 2 < ‖1 - b‖ ∧
    -(‖1 - b‖ * ‖(1 : ℂ)‖ / 2) < ((1 - b) * starRingEnd ℂ 1).re
  have h1 : 1 - ‖b‖ ≤ ‖1 - b‖ := by
    have := norm_sub_norm_le (1 : ℂ) b
    rwa [norm_one] at this
  have h3 : 0 ≤ ‖1 - b‖ := norm_nonneg _
  have hbre : |b.re| ≤ ‖b‖ := Complex.abs_re_le_norm b
  have hbim : |b.im| ≤ ‖b‖ := Complex.abs_im_le_norm b
  simp only [norm_one, map_one, mul_one, Complex.sub_re, Complex.one_re, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.one_im, sub_zero, mul_zero]
  refine ⟨ha, ?_, ?_⟩
  · linarith
  · have hre : (1 : ℝ) / 2 < 1 - b.re := by
      have := (abs_le.mp hbre).2
      linarith
    have him_lt : |b.im| < 1 - b.re := by
      have h1 := (abs_le.mp hbim).1
      have h2 := (abs_le.mp hbim).2
      linarith
    have himsq : b.im ^ 2 < (1 - b.re) ^ 2 := by
      have : |b.im| < |1 - b.re| := by
        rwa [abs_of_pos (by linarith : (0 : ℝ) < 1 - b.re)]
      exact (sq_lt_sq).mpr this
    have hsq : ‖1 - b‖ ^ 2 < (2 * (1 - b.re)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, zero_sub, neg_mul_neg]
      nlinarith [himsq, sq_nonneg (1 - b.re)]
    have hpos2 : 0 < 2 * (1 - b.re) := by linarith
    have hlt : ‖1 - b‖ < 2 * (1 - b.re) := by
      have : |‖1 - b‖| < 2 * (1 - b.re) := abs_lt_of_sq_lt_sq hsq hpos2.le
      rwa [abs_of_nonneg (norm_nonneg _)] at this
    linarith [hlt]

private lemma ros_unit_on_ball {a b : ℂ} {u : ℝ} (ha : ‖a‖ ≤ u) (hb : ‖b‖ ≤ u)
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

private lemma ros_norm_bounds {z : ℂ} {x : ℝ} (h : ‖z - 1‖ ≤ x) :
    1 - x ≤ ‖z‖ ∧ ‖z‖ ≤ 1 + x := by
  have h1 : |‖z‖ - ‖(1 : ℂ)‖| ≤ ‖z - 1‖ := abs_norm_sub_norm_le z 1
  rw [norm_one] at h1
  have h2 := abs_le.1 (h1.trans h)
  constructor <;> linarith [h2.1, h2.2]

private lemma ros_mem_slit {z : ℂ} {x : ℝ} (h : ‖z - 1‖ ≤ x) (hx : x < 1) :
    z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have h1 := (Complex.abs_re_le_norm (z - 1)).trans h
  have h2 := abs_le.1 h1
  simp only [Complex.sub_re, Complex.one_re] at h2
  linarith [h2.1]

private lemma ros_ne_zero {z : ℂ} (h : z ∈ Complex.slitPlane) : z ≠ 0 := by
  intro h0
  rw [Complex.mem_slitPlane_iff, h0] at h
  simp at h

private lemma ros_inv_norm {u : ℂ} (h : ‖u - 1‖ < 1 / 8) : ‖u⁻¹‖ ≤ 8 / 7 := by
  have hu : 7 / 8 ≤ ‖u‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (1 - u)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at h1
    linarith
  have hu0 : 0 < ‖u‖ := by linarith
  rw [norm_inv, inv_eq_one_div, div_le_iff₀ hu0]
  linarith

private lemma ros_term_bound {U x : ℂ} {G : ℝ} (j : ℕ) (hG : 0 ≤ G) (hU : ‖U - 1‖ < 1 / 8)
    (hx : ‖x‖ ≤ G ^ (j + 1) * (j.factorial : ℝ)) :
    ‖U⁻¹ ^ j * x‖ ≤ (2 * G) ^ (j + 1) * (j.factorial : ℝ) := by
  have hn := ros_inv_norm hU
  have h1 : ‖U⁻¹‖ ^ j ≤ (8 / 7 : ℝ) ^ j := pow_le_pow_left₀ (norm_nonneg _) hn j
  have h2 : (8 / 7 : ℝ) ^ j ≤ 2 ^ (j + 1) :=
    ((pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8 / 7) (by norm_num : (8 / 7 : ℝ) ≤ 2) j).trans
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ j)))
  rw [norm_mul, norm_pow]
  calc ‖U⁻¹‖ ^ j * ‖x‖ ≤ 2 ^ (j + 1) * (G ^ (j + 1) * (j.factorial : ℝ)) :=
        mul_le_mul (h1.trans h2) hx (norm_nonneg _) (by positivity)
    _ = (2 * G) ^ (j + 1) * (j.factorial : ℝ) := by ring

private lemma ros_bounded_add {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (w v : ComplexSpace a) :
    additiveBComplexBounded C (w + v) =
      additiveBComplexBounded C w + additiveBComplexBounded C v := by
  unfold additiveBComplexBounded
  have hre : (fun j : Fin a => ((w + v) j).re) =
      (fun j => (w j).re) + (fun j => (v j).re) := by
    ext j; simp
  have him : (fun j : Fin a => ((w + v) j).im) =
      (fun j => (w j).im) + (fun j => (v j).im) := by
    ext j; simp
  rw [hre, him, C.layout.map_add, C.layout.map_add]
  ext <;> simp [complexify] <;> ring

private lemma ros_bounded_smul {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (z : ℂ) (w : ComplexSpace a) :
    additiveBComplexBounded C (z • w) = z • additiveBComplexBounded C w := by
  unfold additiveBComplexBounded
  have hre : (fun j : Fin a => ((z • w) j).re) =
      z.re • (fun j => (w j).re) - z.im • (fun j => (w j).im) := by
    ext j; simp [smul_eq_mul]
  have him : (fun j : Fin a => ((z • w) j).im) =
      z.im • (fun j => (w j).re) + z.re • (fun j => (w j).im) := by
    ext j; simp [smul_eq_mul]; ring
  rw [hre, him, C.layout.map_sub, C.layout.map_smul, C.layout.map_smul,
    C.layout.map_add, C.layout.map_smul, C.layout.map_smul]
  ext <;> apply Complex.ext <;>
    simp [complexify, smul_eq_mul, Complex.mul_re, Complex.mul_im] <;> ring

private lemma ros_bounded_analytic {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) :
    AnalyticOnNhd ℂ (additiveBComplexBounded C) Set.univ := by
  classical
  let B : ComplexSpace a →ₗ[ℂ] AdditiveBBoundedPoint S :=
    { toFun := additiveBComplexBounded C
      map_add' := ros_bounded_add C
      map_smul' := ros_bounded_smul C }
  let L : ComplexSpace a →L[ℂ] AdditiveBBoundedPoint S :=
    ⟨B, B.continuous_of_finiteDimensional⟩
  change AnalyticOnNhd ℂ B Set.univ
  exact L.analyticOnNhd _

set_option maxHeartbeats 2000000 in
private lemma ros_formal_eq (G : AdditiveLateralGeometry) (S : AdditiveBSpec) (upper : Bool)
    (R : ℝ) {q Q : ℂ} (y : AdditiveBBoundedPoint S) (W u : ℂ) (hq : q ≠ 0) (hQ : Q ≠ 0)
    (hD : additiveBDenominator S ≠ 0)
    (hU : residualOuterUnit S (chargeArguments (additiveBDenominator S) q Q) y ≠ 0)
    (hlogq : G.logarithm upper ‖q‖ R q = Complex.log q)
    (hlogW : G.logarithm upper ‖q‖ R W = Complex.log W)
    (hlogsplit : Complex.log W = Complex.log Q +
      Complex.log (residualOuterUnit S (chargeArguments (additiveBDenominator S) q Q) y))
    (hW : W = Q * residualOuterUnit S (chargeArguments (additiveBDenominator S) q Q) y) :
    additiveBFormalArguments G S upper ‖q‖ R (passagePointB S q Q W y u) =
      residualOuterFormalArguments S (chargeArguments (additiveBDenominator S) q Q) y u := by
  have hζ0 : chargeArguments (additiveBDenominator S) q Q 0 ^ additiveBDenominator S = q / Q :=
    ros_zeta0_pow hD hq hQ
  have hexpU : ∀ e : ℂ, Complex.exp (e * Complex.log
      (residualOuterUnit S (chargeArguments (additiveBDenominator S) q Q) y)) =
      residualOuterUnit S (chargeArguments (additiveBDenominator S) q Q) y ^ e := fun e => by
    rw [Complex.cpow_def_of_ne_zero hU, mul_comm]
  have hqlog : Complex.exp (Complex.log q - Complex.log Q) = q / Q := by
    rw [Complex.exp_sub, Complex.exp_log hq, Complex.exp_log hQ]
  set U := residualOuterUnit S (chargeArguments (additiveBDenominator S) q Q) y
  have hslow : ∀ j : Fin S.slow.count,
      lateralSlowProfiles G S.slow upper ‖q‖ R (passagePointB S q Q W y u).1
        (Fin.castAdd 1 j) =
        y.2.1 j * U ^ ((S.slow.exponent j : ℚ) : ℂ) *
          (if S.slow.exponent j < 0 then
            chargeArguments (additiveBDenominator S) q Q 0 ^ residualNegativePower S j else 1) := by
    intro j
    have hne := S.slow.nonzero j
    simp only [lateralSlowProfiles, passagePointB, additiveSlowWeight, Fin.append_left]
    rw [hlogW, hlogsplit]
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hn := ros_negPower_cast S j hneg
      have hz := ros_zeta0_negpow hq hQ hD hn
      have hpos' : ¬ (0 < S.slow.exponent j) := not_lt.mpr hneg.le
      rw [hlogq]
      simp only [hneg, hpos', if_true, if_false]
      have h1 : Complex.exp (((S.slow.exponent j : ℚ) : ℂ) * (Complex.log Q + Complex.log U -
          Complex.log q)) =
          Complex.exp (((S.slow.exponent j : ℚ) : ℂ) * (Complex.log Q - Complex.log q)) *
          Complex.exp (((S.slow.exponent j : ℚ) : ℂ) * Complex.log U) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      rw [h1, hz, hexpU]
      ring
    · have hneg' : ¬ (S.slow.exponent j < 0) := not_lt.mpr hpos.le
      simp only [hpos, hneg', if_true, if_false]
      have h2 : Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log Q) *
          Complex.exp (((S.slow.exponent j : ℚ) : ℂ) * (Complex.log Q + Complex.log U)) =
          Complex.exp (((S.slow.exponent j : ℚ) : ℂ) * Complex.log U) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      rw [← hexpU, mul_one, mul_assoc, h2]
  have hcorr : lateralSlowProfiles G S.slow upper ‖q‖ R (passagePointB S q Q W y u).1
      (Fin.last S.slow.count) =
      y.1 * chargeArguments (additiveBDenominator S) q Q 0 ^ additiveBDenominator S / U := by
    simp only [lateralSlowProfiles, passagePointB, additiveSlowWeight]
    rw [show Fin.last S.slow.count = Fin.natAdd S.slow.count 0 from rfl]
    simp only [Fin.append_left, Fin.append_right]
    have hneg1 : ¬ ((0 : ℚ) < -1) := by norm_num
    simp only [hneg1, if_false]
    rw [hlogW, hlogq, hlogsplit]
    have h3 : Complex.exp (((-1 : ℚ) : ℂ) * (Complex.log Q + Complex.log U - Complex.log q)) =
        q / Q / U := by
      rw [show ((-1 : ℚ) : ℂ) * (Complex.log Q + Complex.log U - Complex.log q) =
          (Complex.log q - Complex.log Q) + (-Complex.log U) by push_cast; ring,
        Complex.exp_add, Complex.exp_neg, Complex.exp_log hU, hqlog]
      ring
    rw [h3, hζ0]
    ring
  funext i
  simp only [additiveBFormalArguments, residualOuterFormalArguments]
  refine Fin.addCases (fun k => ?_) (fun m => ?_) i
  · rw [Fin.append_left, Fin.append_left]
    refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [hcorr]
      rw [show Fin.last S.slow.count = Fin.natAdd S.slow.count 0 from rfl, Fin.append_right]
    · rw [show Fin.castSucc j = Fin.castAdd 1 j from rfl, Fin.append_left]
      exact hslow j
  · rw [Fin.append_right, Fin.append_right]
    refine Fin.addCases (fun _ => ?_) (fun t => ?_) m
    · simp [passagePointB, Fin.append_left]
    · simp [passagePointB, Fin.append_right]

private lemma ros_cpow_le_two {U : ℂ} {x E e : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2)
    (hU : ‖U - 1‖ ≤ x) (hxE : 2 * x * E ≤ 1 / 2) (he : |e| ≤ E) :
    ‖U ^ (e : ℂ)‖ ≤ 2 := by
  have hb := ros_norm_bounds hU
  exact (ros_norm_cpow_le hx0 hx hb.1 hb.2 he).trans (ros_exp_le_two hxE)

private lemma ros_slow_abs (S : AdditiveBSpec) (j : Fin S.slow.count) :
    |((S.slow.exponent j : ℚ) : ℝ)| ≤ (additiveBRoomExponentBound (additiveBRoomData S) : ℝ) := by
  have hceil : |((S.slow.exponent j : ℚ) : ℝ)| ≤
      (⌈|((S.slow.exponent j : ℚ) : ℝ)|⌉₊ : ℝ) := Nat.le_ceil _
  have hsum : ⌈|((S.slow.exponent j : ℚ) : ℝ)|⌉₊ ≤
      ∑ i : Fin S.slow.count, ⌈|((S.slow.exponent i : ℚ) : ℝ)|⌉₊ :=
    Finset.single_le_sum (f := fun i => ⌈|((S.slow.exponent i : ℚ) : ℝ)|⌉₊)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hE : ∑ i : Fin S.slow.count, ⌈|((S.slow.exponent i : ℚ) : ℝ)|⌉₊ ≤
      additiveBRoomExponentBound (additiveBRoomData S) := by
    unfold additiveBRoomExponentBound additiveBRoomData
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  exact hceil.trans (Nat.cast_le.mpr (hsum.trans hE))

private lemma ros_right_abs (S : AdditiveBSpec) (j : Fin S.right.count) :
    |((S.rightPower j : ℚ) : ℝ)| ≤ (additiveBRoomExponentBound (additiveBRoomData S) : ℝ) := by
  have hceil : |((S.rightPower j : ℚ) : ℝ)| ≤
      (⌈|((S.rightPower j : ℚ) : ℝ)|⌉₊ : ℝ) := Nat.le_ceil _
  have hterm : ⌈|((S.rightPower j : ℚ) : ℝ)|⌉₊ ≤
      ⌈|((S.rightPower j : ℚ) : ℝ)|⌉₊ + S.right.weight j := Nat.le_add_right _ _
  have hsum : ⌈|((S.rightPower j : ℚ) : ℝ)|⌉₊ + S.right.weight j ≤
      ∑ i : Fin S.right.count, (⌈|((S.rightPower i : ℚ) : ℝ)|⌉₊ + S.right.weight i) :=
    Finset.single_le_sum (f := fun i => ⌈|((S.rightPower i : ℚ) : ℝ)|⌉₊ + S.right.weight i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hE : ∑ i : Fin S.right.count, (⌈|((S.rightPower i : ℚ) : ℝ)|⌉₊ + S.right.weight i) ≤
      additiveBRoomExponentBound (additiveBRoomData S) := by
    unfold additiveBRoomExponentBound additiveBRoomData
    exact Nat.le_add_left _ _
  exact hceil.trans (Nat.cast_le.mpr (hterm.trans (hsum.trans hE)))

private lemma ros_den_eq (S : AdditiveBSpec) :
    additiveBRoomDenominator (additiveBRoomData S) = additiveBDenominator S := rfl

private lemma ros_core_mul {S : AdditiveBSpec} {c' : ℝ}
    (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S)) :
    c' * (8 * additiveBChargeRadius (additiveBDenominator S)) ^
        (additiveBDenominator S * (1 + additiveBRoomExponentBound (additiveBRoomData S))) ≤
      1 / 4096 := by
  have hden := ros_den_eq S
  unfold additiveBChargeCoreFraction at hcc
  rw [hden] at hcc
  have hpos : 0 < (8 * additiveBChargeRadius (additiveBDenominator S)) ^
      (additiveBDenominator S * (1 + additiveBRoomExponentBound (additiveBRoomData S))) := by
    apply pow_pos
    unfold additiveBChargeRadius
    positivity
  exact ((le_div_iff₀ hpos).mp hcc).trans (ros_roomFraction_le _)

private lemma ros_monomial_le {n : ℕ} {v : Fin n → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hv : ∀ i, ‖v i‖ ≤ ρ) (μ : Fin n → ℕ) :
    ‖fastMonomial v μ‖ ≤ ρ ^ additiveFastDegree μ := by
  unfold fastMonomial additiveFastDegree
  calc ‖∏ i, v i ^ μ i‖ = ∏ i, ‖v i ^ μ i‖ := norm_prod _ _
    _ = ∏ i, ‖v i‖ ^ μ i := by simp [norm_pow]
    _ ≤ ∏ i, ρ ^ μ i :=
        Finset.prod_le_prod₀ (fun i _ => pow_nonneg (norm_nonneg (v i)) (μ i))
          (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hv i) (μ i))
    _ = ρ ^ ∑ i, μ i := by rw [Finset.prod_pow_eq_pow_sum]

private lemma ros_tail_le {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    (A : AdditiveBFormalCoefficients T) (kind : Bool) (r : AdditiveBTailRequest S) (j : ℕ)
    {x : AdditiveBSlowArguments S} {v : ComplexSpace r.dimension}
    (hx : x ∈ additiveBFormalBox S (4 * A.profileRadius) (4 * A.ordinaryRadius))
    (hv : ‖v‖ < A.fastRadius) :
    ‖A.formalTail kind r 0 j (x, v)‖ ≤
      A.tailConstant kind r 0 ^ (j + 1) * (j.factorial : ℝ) := by
  have hsum := A.formal_tail_sum kind r 0 j x v hx hv
  have hcoord : ∀ i, ‖v i‖ ≤ A.fastRadius := fun i =>
    le_of_lt ((pi_norm_lt_iff A.fastRadius_positive).1 hv i)
  have hmaj : ∀ ν, ‖additiveBFormalEntry A.coefficient ⟨kind, r.index ν, 0⟩ j x *
      fastMonomial v ν‖ ≤
      A.formalMajorant kind r 0 j ν * A.fastRadius ^ additiveFastDegree ν := by
    intro ν
    have he := A.formal_majorizes kind r 0 j ν x hx
    have hm := ros_monomial_le A.fastRadius_positive.le hcoord ν
    calc ‖additiveBFormalEntry A.coefficient ⟨kind, r.index ν, 0⟩ j x * fastMonomial v ν‖
        ≤ ‖additiveBFormalEntry A.coefficient ⟨kind, r.index ν, 0⟩ j x‖ * ‖fastMonomial v ν‖ :=
          norm_mul_le _ _
      _ ≤ A.formalMajorant kind r 0 j ν * A.fastRadius ^ additiveFastDegree ν :=
          mul_le_mul he hm (norm_nonneg _) (A.formalMajorant_nonnegative kind r 0 j ν)
  have hHas := (A.formal_summable kind r 0 j).hasSum
  exact (hsum.norm_le_of_bounded hHas hmaj).trans (A.formal_tail_gevrey kind r 0 j)

set_option maxHeartbeats 4000000 in
private lemma ros_on_polydisc
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    {ζ : Fin 5 → ℂ} {y : AdditiveBBoundedPoint S} {u : ℂ}
    (hζ : ζ ∈ Metric.ball (0 : Fin 5 → ℂ)
      (6 * additiveBChargeRadius (additiveBDenominator S)))
    (hδ : ‖y.1‖ < 7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius)
      T.geometry.tilt) (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
    (hχ : ‖y.2.1‖ < 7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius)
      T.geometry.tilt) (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
    (hdv : ‖y.2.2.2.1‖ < 7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius)
      T.geometry.tilt) (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
    (hη : ‖y.2.2.2.2.2 - complexify S.parameterCenter‖ < 7 / 4 * (c' * P.ordinaryRadius))
    (hu : ‖u - (S.stateCenter : ℂ)‖ < residualStateRadius A) :
    let d := additiveBDenominator S
    let r := additiveBChargeRadius d
    let U := residualOuterUnit S ζ y
    ‖U - 1‖ < 1 / 8 ∧ U ≠ 0 ∧ U ∈ Complex.slitPlane ∧
      ((1 : ℂ), y.1 * ζ 0 ^ d, 1 - y.1 * ζ 0 ^ (d - 1) * ζ 1) ∈ inverseActionRoom ∧
      residualOuterFormalArguments S ζ y u ∈
        additiveBFormalBox S (4 * A.formal.profileRadius) (4 * A.formal.ordinaryRadius) ∧
      ‖(fun i => y.2.2.2.1 i * U ^ ((S.rightPower i : ℚ) : ℂ))‖ < A.formal.fastRadius := by
  intro d r U
  have hr : 0 < r := additiveBChargeRadius_pos d
  have hr_def : r = 16 * (d : ℝ) + 32 := by simp [r, additiveBChargeRadius]
  have hdnn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hR : 2 ≤ 6 * r := by rw [hr_def]; linarith [hdnn]
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (additiveBDenominator_pos S).ne'
  set m0 : ℝ := min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
    (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)
  have hm8 : m0 ≤ 1 / 8 := by
    have ht : m0 ≤ T.geometry.tilt := (min_le_left _ _).trans (min_le_right _ _)
    exact ht.trans T.geometry.tilt_small.le
  have hmP : m0 ≤ P.profileRadius :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hmF : m0 ≤ A.formal.fastRadius :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hm0 : 0 ≤ m0 := by
    refine le_min (le_min (le_min ?_ ?_) ?_) ?_
    · exact P.profileRadius_positive.le
    · exact A.formal.fastRadius_positive.le
    · exact T.geometry.tilt_positive.le
    · exact mul_nonneg (div_nonneg P.ordinaryRadius_positive.le T.stateRadius_positive.le)
        A.formal.fastRadius_positive.le
  have hcore := ros_core_mul hcc
  have hsix : (6 * r) ^ (d * (1 + additiveBRoomExponentBound (additiveBRoomData S))) ≤
      (8 * r) ^ (d * (1 + additiveBRoomExponentBound (additiveBRoomData S))) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hcore6 : c' * (6 * r) ^ (d * (1 + additiveBRoomExponentBound (additiveBRoomData S))) ≤
      1 / 4096 := by
    have := mul_le_mul_of_nonneg_left hsix hc'.le
    linarith
  have hsmallδ := ros_small c' m0 (6 * r) d (additiveBRoomExponentBound (additiveBRoomData S))
    hc' hm8 hR hd1 hcore6 hδ
  have hζn : ‖ζ‖ < 6 * r := by rwa [Metric.mem_ball, dist_zero_right] at hζ
  have hζ0 : ‖ζ 0‖ < 6 * r := (pi_norm_lt_iff (by linarith : 0 < 6 * r)).1 hζn 0
  have hζ1 : ‖ζ 1‖ < 6 * r := (pi_norm_lt_iff (by linarith : 0 < 6 * r)).1 hζn 1
  set uδ : ℝ := ‖y.1‖ * (6 * r) ^ d
  have huδ : uδ < 7 / 131072 := hsmallδ.1
  have ha : ‖y.1 * ζ 0 ^ d‖ ≤ uδ := by
    rw [norm_mul, norm_pow]
    have hpow : ‖ζ 0‖ ^ d ≤ (6 * r) ^ d :=
      pow_le_pow_left₀ (norm_nonneg _) hζ0.le d
    have hy0 : 0 ≤ ‖y.1‖ := norm_nonneg _
    calc ‖y.1‖ * ‖ζ 0‖ ^ d ≤ ‖y.1‖ * (6 * r) ^ d :=
          mul_le_mul_of_nonneg_left hpow hy0
      _ = uδ := rfl
  have hb : ‖y.1 * ζ 0 ^ (d - 1) * ζ 1‖ ≤ uδ := by
    rw [norm_mul, norm_mul, norm_pow]
    have hle : ‖ζ 0‖ ^ (d - 1) ≤ (6 * r) ^ (d - 1) :=
      pow_le_pow_left₀ (norm_nonneg _) hζ0.le _
    have hmul : ‖ζ 0‖ ^ (d - 1) * ‖ζ 1‖ < (6 * r) ^ d := by
      have hR0 : 0 < (6 * r) ^ (d - 1) := pow_pos (by linarith) _
      calc ‖ζ 0‖ ^ (d - 1) * ‖ζ 1‖ ≤ (6 * r) ^ (d - 1) * ‖ζ 1‖ :=
            mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        _ < (6 * r) ^ (d - 1) * (6 * r) := mul_lt_mul_of_pos_left hζ1 hR0
        _ = (6 * r) ^ d := by rw [← pow_succ, Nat.sub_add_cancel hd1]
    have hy0 : 0 ≤ ‖y.1‖ := norm_nonneg _
    have : ‖y.1‖ * (‖ζ 0‖ ^ (d - 1) * ‖ζ 1‖) ≤ ‖y.1‖ * (6 * r) ^ d := by
      exact mul_le_mul_of_nonneg_left hmul.le hy0
    linarith
  have hmem := ros_mem_room (a := y.1 * ζ 0 ^ d) (b := y.1 * ζ 0 ^ (d - 1) * ζ 1)
    (by linarith) (by linarith)
  have hU := ros_unit_on_ball ha hb (by positivity) (by linarith) hmem
  have hU8 : ‖U - 1‖ < 1 / 8 := by
    have hEq : U = inverseAction (1, y.1 * ζ 0 ^ d,
        1 - y.1 * ζ 0 ^ (d - 1) * ζ 1) := by simp [U, residualOuterUnit, d]
    rw [hEq]
    have : 18 * uδ < 1 / 8 := by linarith [huδ]
    linarith [hU]
  have hUle : ‖U - 1‖ ≤ 1 / 8 := hU8.le
  have hslit := ros_mem_slit hUle (by norm_num : (1 / 8 : ℝ) < 1)
  have hne := ros_ne_zero hslit
  have hinv := ros_inv_norm hU8
  set E : ℕ := additiveBRoomExponentBound (additiveBRoomData S)
  have hxE : 2 * (18 * uδ) * E ≤ 1 / 2 := by
    have h2 : ‖y.1‖ * (6 * r) ^ d * E ≤ 7 / 131072 := hsmallδ.2
    have : (18 * uδ) = 18 * (‖y.1‖ * (6 * r) ^ d) := rfl
    nlinarith
  have hx2 : 18 * uδ ≤ 1 / 2 := by linarith
  have hpowU : ∀ e : ℝ, |e| ≤ (E : ℝ) → ‖U ^ (e : ℂ)‖ ≤ 2 := fun e he =>
    ros_cpow_le_two (by positivity) hx2 hU hxE he
  have hc4096 : c' ≤ 1 / 4096 := hcc.trans (ros_core_le _)
  have hprof4 : 0 < 4 * A.formal.profileRadius := by linarith [A.formal.profileRadius_positive]
  have hord4 : 0 < 4 * A.formal.ordinaryRadius := by linarith [A.formal.ordinaryRadius_positive]
  have hcoreP : m0 * (c' * (8 * r) ^ (d * (1 + E))) ≤ P.profileRadius / 4096 := by
    have h1 : m0 ≤ P.profileRadius := hmP
    have h2 : c' * (8 * r) ^ (d * (1 + E)) ≤ 1 / 4096 := hcore
    calc m0 * (c' * (8 * r) ^ (d * (1 + E))) ≤ P.profileRadius * (1 / 4096) :=
          mul_le_mul h1 h2 (mul_nonneg hc'.le (pow_nonneg (by linarith) _))
            P.profileRadius_positive.le
      _ = P.profileRadius / 4096 := by ring
  have htwo : (7 / 2) * (P.profileRadius / 4096) < A.formal.profileRadius := by
    nlinarith [P.profile_inside, P.profileRadius_positive, A.formal.profileRadius_positive]
  have hnegpow : ∀ j : Fin S.slow.count, S.slow.exponent j < 0 →
      ‖ζ 0 ^ residualNegativePower S j‖ ≤ (8 * r) ^ (d * (1 + E)) := by
    intro j hj
    have hdvd := ros_den_dvd_slow S j
    have habs := ros_slow_abs S j
    have hq : -(S.slow.exponent j) ≤ (E : ℚ) := by
      have habs' : -((S.slow.exponent j : ℚ) : ℝ) ≤ (E : ℝ) := by
        rw [abs_of_nonpos (by exact_mod_cast hj.le)] at habs
        simpa using habs
      exact_mod_cast habs'
    have hn := ros_neg_power_le (S.slow.exponent j) d E hdvd hq
    have hbase : ‖ζ 0‖ ≤ 8 * r := by linarith
    have hN : residualNegativePower S j ≤ d * (1 + E) :=
      hn.trans (Nat.mul_le_mul_left d (Nat.le_add_left E 1))
    have h8 : 1 ≤ 8 * r := by rw [hr_def]; linarith [hdnn]
    calc ‖ζ 0 ^ residualNegativePower S j‖ = ‖ζ 0‖ ^ residualNegativePower S j := norm_pow _ _
      _ ≤ (8 * r) ^ residualNegativePower S j :=
          pow_le_pow_left₀ (norm_nonneg _) hbase _
      _ ≤ (8 * r) ^ (d * (1 + E)) := pow_le_pow_right₀ h8 hN
  have hbox_prof : ‖fun i : Fin (S.slow.count + 1) =>
      residualOuterFormalArguments S ζ y u (Fin.castAdd (1 + S.ordinaryDimension) i)‖ <
      4 * A.formal.profileRadius := by
    rw [pi_norm_lt_iff hprof4]
    intro i
    induction i using Fin.lastCases with
    | last =>
      rw [show Fin.last S.slow.count = Fin.natAdd S.slow.count 0 from rfl]
      simp only [residualOuterFormalArguments, Fin.append_left, Fin.append_right]
      have hquot : ‖y.1 * ζ 0 ^ d / U‖ ≤ uδ * (8 / 7) := by
        rw [norm_div, div_eq_mul_inv, ← norm_inv]
        exact mul_le_mul ha hinv (norm_nonneg _) (by positivity)
      have huδP : uδ * (8 / 7) < A.formal.profileRadius := by
        have hpowd : (6 * r) ^ d ≤ (8 * r) ^ (d * (1 + E)) := by
          have h6 : (6 * r) ^ d ≤ (8 * r) ^ d := pow_le_pow_left₀ (by linarith) (by linarith) d
          have h8 : 1 ≤ 8 * r := by rw [hr_def]; linarith [hdnn]
          have hdE : d ≤ d * (1 + E) :=
            le_mul_of_one_le_right (Nat.zero_le d) (Nat.le_add_right 1 E)
          exact h6.trans (pow_le_pow_right₀ h8 hdE)
        have hstrict : uδ < 7 / 4 * (c' * m0) * (8 * r) ^ (d * (1 + E)) := by
          calc uδ = ‖y.1‖ * (6 * r) ^ d := rfl
            _ < 7 / 4 * (c' * m0) * (6 * r) ^ d :=
                mul_lt_mul_of_pos_right hδ (pow_pos (by linarith) _)
            _ ≤ 7 / 4 * (c' * m0) * (8 * r) ^ (d * (1 + E)) :=
                mul_le_mul_of_nonneg_left hpowd
                  (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 4) (mul_nonneg hc'.le hm0))
        have h2 : 7 / 4 * (c' * m0) * (8 * r) ^ (d * (1 + E)) * (8 / 7) ≤
            2 * (P.profileRadius / 4096) := by
          calc 7 / 4 * (c' * m0) * (8 * r) ^ (d * (1 + E)) * (8 / 7)
              = 2 * (m0 * (c' * (8 * r) ^ (d * (1 + E)))) := by ring
            _ ≤ 2 * (P.profileRadius / 4096) :=
                mul_le_mul_of_nonneg_left hcoreP (by norm_num)
        have h3 : 2 * (P.profileRadius / 4096) < A.formal.profileRadius := by
          nlinarith [P.profile_inside, P.profileRadius_positive, A.formal.profileRadius_positive]
        have : uδ * (8 / 7) < 7 / 4 * (c' * m0) * (8 * r) ^ (d * (1 + E)) * (8 / 7) :=
          mul_lt_mul_of_pos_right hstrict (by norm_num)
        exact (this.trans_le h2).trans h3
      exact hquot.trans_lt (huδP.trans (by linarith [A.formal.profileRadius_positive]))
    | cast j =>
      rw [show Fin.castSucc j = Fin.castAdd 1 j from rfl]
      simp only [residualOuterFormalArguments, Fin.append_left]
      by_cases hj : S.slow.exponent j < 0
      · simp only [hj, if_true]
        have he := hpowU _ (ros_slow_abs S j)
        have hζp := hnegpow j hj
        have hcoord : ‖y.2.1 j‖ ≤ ‖y.2.1‖ := norm_le_pi_norm _ j
        have hle : ‖y.2.1 j * U ^ ((S.slow.exponent j : ℚ) : ℂ) *
            ζ 0 ^ residualNegativePower S j‖ ≤
            ‖y.2.1‖ * 2 * (8 * r) ^ (d * (1 + E)) := by
          rw [norm_mul, norm_mul]
          have he' : ‖U ^ ((S.slow.exponent j : ℚ) : ℂ)‖ ≤ 2 := by
            simpa [Complex.ofReal_ratCast] using he
          calc ‖y.2.1 j‖ * ‖U ^ ((S.slow.exponent j : ℚ) : ℂ)‖ *
                ‖ζ 0 ^ residualNegativePower S j‖
              ≤ ‖y.2.1‖ * ‖U ^ ((S.slow.exponent j : ℚ) : ℂ)‖ *
                  ‖ζ 0 ^ residualNegativePower S j‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hcoord (norm_nonneg _)) (norm_nonneg _)
            _ ≤ ‖y.2.1‖ * 2 * ‖ζ 0 ^ residualNegativePower S j‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left he' (norm_nonneg _)) (norm_nonneg _)
            _ ≤ ‖y.2.1‖ * 2 * (8 * r) ^ (d * (1 + E)) :=
                mul_le_mul_of_nonneg_left hζp
                  (mul_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2))
        have hlt : ‖y.2.1‖ * 2 * (8 * r) ^ (d * (1 + E)) < A.formal.profileRadius := by
          rw [mul_assoc]
          have hpos : 0 < 2 * (8 * r) ^ (d * (1 + E)) := by positivity
          calc ‖y.2.1‖ * (2 * (8 * r) ^ (d * (1 + E)))
              < (7 / 4 * (c' * m0)) * (2 * (8 * r) ^ (d * (1 + E))) :=
                mul_lt_mul_of_pos_right hχ hpos
            _ = 7 / 2 * (m0 * (c' * (8 * r) ^ (d * (1 + E)))) := by ring
            _ ≤ 7 / 2 * (P.profileRadius / 4096) :=
                mul_le_mul_of_nonneg_left hcoreP (by norm_num)
            _ < A.formal.profileRadius := htwo
        exact hle.trans_lt (hlt.trans (by linarith [A.formal.profileRadius_positive]))
      · simp only [hj, if_false, mul_one]
        have he := hpowU _ (ros_slow_abs S j)
        have hcoord : ‖y.2.1 j‖ ≤ ‖y.2.1‖ := norm_le_pi_norm _ j
        have hle : ‖y.2.1 j * U ^ ((S.slow.exponent j : ℚ) : ℂ)‖ ≤ ‖y.2.1‖ * 2 := by
          rw [norm_mul]
          exact mul_le_mul hcoord he (norm_nonneg _) (norm_nonneg _)
        have hlt : ‖y.2.1‖ * 2 < A.formal.profileRadius := by
          calc ‖y.2.1‖ * 2 < 7 / 4 * (c' * m0) * 2 := mul_lt_mul_of_pos_right hχ (by norm_num)
            _ = 7 / 2 * (c' * m0) := by ring
            _ ≤ 7 / 2 * ((1 / 4096) * P.profileRadius) :=
                mul_le_mul_of_nonneg_left
                  ((mul_le_mul_of_nonneg_right hc4096 hm0).trans
                    (mul_le_mul_of_nonneg_left hmP (by norm_num : (0 : ℝ) ≤ 1 / 4096)))
                  (by norm_num : (0 : ℝ) ≤ 7 / 2)
            _ < A.formal.profileRadius := by
                simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using htwo
        exact hle.trans_lt (hlt.trans (by linarith [A.formal.profileRadius_positive]))
  have hbox_ord : ‖(fun i : Fin (1 + S.ordinaryDimension) =>
      residualOuterFormalArguments S ζ y u (Fin.natAdd (S.slow.count + 1) i)) -
        additiveBSlowCenter S‖ < 4 * A.formal.ordinaryRadius := by
    rw [pi_norm_lt_iff hord4]
    intro i
    rw [Pi.sub_apply]
    induction i using Fin.addCases with
    | left s0 =>
      have harg : residualOuterFormalArguments S ζ y u
          (Fin.natAdd (S.slow.count + 1) (Fin.castAdd S.ordinaryDimension s0)) = u := by
        simp only [residualOuterFormalArguments, Fin.append_right, Fin.append_left]
      have hcenter : additiveBSlowCenter S (Fin.castAdd S.ordinaryDimension s0) =
          (S.stateCenter : ℂ) := by
        simp only [additiveBSlowCenter, Fin.append_left]
      rw [harg, hcenter]
      exact hu.trans (by unfold residualStateRadius; linarith [A.formal.ordinaryRadius_positive])
    | right t =>
      have harg : residualOuterFormalArguments S ζ y u
          (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 t)) = y.2.2.2.2.2 t := by
        simp only [residualOuterFormalArguments, Fin.append_right]
      have hcenter : additiveBSlowCenter S (Fin.natAdd 1 t) =
          complexify S.parameterCenter t := by
        simp only [additiveBSlowCenter, Fin.append_right]
      rw [harg, hcenter]
      have hle := norm_le_pi_norm (y.2.2.2.2.2 - complexify S.parameterCenter) t
      rw [Pi.sub_apply] at hle
      have hsmall : ‖y.2.2.2.2.2 - complexify S.parameterCenter‖ <
          4 * A.formal.ordinaryRadius := by
        calc ‖y.2.2.2.2.2 - complexify S.parameterCenter‖
            < 7 / 4 * (c' * P.ordinaryRadius) := hη
          _ ≤ 7 / 4 * ((1 / 4096) * P.ordinaryRadius) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hc4096 P.ordinaryRadius_positive.le)
                (by norm_num : (0 : ℝ) ≤ 7 / 4)
          _ < 4 * A.formal.ordinaryRadius := by
              nlinarith [P.ordinary_inside, P.ordinaryRadius_positive,
                A.formal.ordinaryRadius_positive]
      exact hle.trans_lt hsmall
  have hfast : ‖fun i => y.2.2.2.1 i * U ^ ((S.rightPower i : ℚ) : ℂ)‖ <
      A.formal.fastRadius := by
    rw [pi_norm_lt_iff A.formal.fastRadius_positive]
    intro i
    have he := hpowU _ (ros_right_abs S i)
    have hdi : ‖y.2.2.2.1 i‖ ≤ ‖y.2.2.2.1‖ := norm_le_pi_norm _ i
    have hle : ‖y.2.2.2.1 i * U ^ ((S.rightPower i : ℚ) : ℂ)‖ ≤ ‖y.2.2.2.1‖ * 2 := by
      rw [norm_mul]
      exact mul_le_mul hdi he (norm_nonneg _) (norm_nonneg _)
    have hlt : ‖y.2.2.2.1‖ * 2 < A.formal.fastRadius := by
      calc ‖y.2.2.2.1‖ * 2 < 7 / 4 * (c' * m0) * 2 := mul_lt_mul_of_pos_right hdv (by norm_num)
        _ = 7 / 2 * (c' * m0) := by ring
        _ ≤ 7 / 2 * ((1 / 4096) * A.formal.fastRadius) :=
            mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_right hc4096 hm0).trans
                (mul_le_mul_of_nonneg_left hmF (by norm_num : (0 : ℝ) ≤ 1 / 4096)))
              (by norm_num : (0 : ℝ) ≤ 7 / 2)
        _ < A.formal.fastRadius := by
            nlinarith [A.formal.fastRadius_positive]
    exact hle.trans_lt hlt
  exact ⟨hU8, hne, hslit, hmem, ⟨hbox_prof, hbox_ord⟩, hfast⟩

private lemma ros_pos_norm {e : ℚ} {χ Q : ℂ} {R : ℝ}
    (he : 0 < e) (hQ : Q ≠ 0) (hR : 0 < R) (hR8 : R ≤ 8 * ‖Q‖) :
    ‖χ * Complex.exp (-((e : ℚ) : ℂ) * Complex.log Q) *
        ((Real.rpow (16 * R) ((e : ℚ) : ℝ) : ℝ) : ℂ)‖ ≤
      ‖χ‖ * (128 : ℝ) ^ ((e : ℚ) : ℝ) := by
  let rj : ℝ := ((e : ℚ) : ℝ)
  have hrj : 0 < rj := Rat.cast_pos.mpr he
  have h16 : 0 < 16 * R := by linarith
  have hQpos : 0 < ‖Q‖ := norm_pos_iff.mpr hQ
  have hexp_norm : ‖Complex.exp (-((e : ℚ) : ℂ) * Complex.log Q)‖ =
      Real.exp (-rj * Real.log ‖Q‖) := by
    rw [Complex.norm_exp]
    congr 1
    simp [rj, Complex.mul_re, Complex.log_re]
  have hrpow_norm : ‖(Real.rpow (16 * R) rj : ℂ)‖ =
      Real.exp (Real.log (16 * R) * rj) := by
    rw [Complex.norm_real, Real.norm_eq_abs, Real.rpow_eq_pow,
      abs_of_nonneg (Real.rpow_nonneg h16.le rj), Real.rpow_def_of_pos h16 rj]
  rw [norm_mul, norm_mul, hexp_norm, hrpow_norm, mul_assoc]
  have hprod : Real.exp (-rj * Real.log ‖Q‖) * Real.exp (Real.log (16 * R) * rj) ≤
      (128 : ℝ) ^ rj := by
    rw [← Real.exp_add, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 128) rj]
    apply Real.exp_le_exp.mpr
    have hsub : -rj * Real.log ‖Q‖ + Real.log (16 * R) * rj =
        rj * Real.log ((16 * R) / ‖Q‖) := by
      rw [Real.log_div h16.ne' hQpos.ne']
      ring
    rw [hsub]
    have hdiv_le : (16 * R) / ‖Q‖ ≤ 128 := (div_le_iff₀ hQpos).mpr (by linarith)
    have hlog_le : Real.log ((16 * R) / ‖Q‖) ≤ Real.log 128 :=
      Real.log_le_log (div_pos h16 hQpos) hdiv_le
    exact (mul_le_mul_of_nonneg_left hlog_le hrj.le).trans_eq (mul_comm _ _)
  exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)

private lemma ros_128_le (S : AdditiveBSpec) {e : ℝ} (he0 : 0 ≤ e)
    (he : e ≤ (additiveBRoomExponentBound (additiveBRoomData S) : ℝ)) :
    (128 : ℝ) ^ e ≤
      (8 * additiveBChargeRadius (additiveBDenominator S)) ^
        (additiveBDenominator S * (1 + additiveBRoomExponentBound (additiveBRoomData S))) := by
  set d := additiveBDenominator S
  set r := additiveBChargeRadius d
  set E := additiveBRoomExponentBound (additiveBRoomData S)
  have hd : 0 < d := additiveBDenominator_pos S
  have hr_def : r = 16 * (d : ℝ) + 32 := by simp [r, additiveBChargeRadius]
  have hdnn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have h8 : (128 : ℝ) ≤ 8 * r := by
    rw [hr_def]
    nlinarith [hdnn]
  have h1 : (1 : ℝ) ≤ 8 * r := by
    rw [hr_def]
    nlinarith [hdnn]
  have hE : E ≤ d * (1 + E) :=
    (Nat.le_add_left E 1).trans (Nat.le_mul_of_pos_left (1 + E) hd)
  calc (128 : ℝ) ^ e ≤ (8 * r) ^ e := Real.rpow_le_rpow (by norm_num) h8 he0
    _ ≤ (8 * r) ^ ((d * (1 + E) : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (he.trans (by exact_mod_cast hE))
    _ = (8 * r) ^ (d * (1 + E)) := Real.rpow_natCast _ _

private lemma ros_slowPoint_eq (S : AdditiveBSpec) (q Q W : ℂ)
    (y : AdditiveBBoundedPoint S) (u : ℂ) :
    additiveBSlowPoint S q W
        (Fin.append
          (Fin.append
            (fun j : Fin S.slow.count =>
              if 0 < S.slow.exponent j then
                y.2.1 j * Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log Q)
              else y.2.1 j)
            (fun _ : Fin 1 => y.1))
          (Fin.append (fun _ : Fin 1 => u) y.2.2.2.2.2)) =
      passagePointB S q Q W y u := by
  set slowFn : Fin S.slow.count → ℂ := fun j =>
    if 0 < S.slow.exponent j then
      y.2.1 j * Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log Q)
    else y.2.1 j
  set amp : Fin (S.slow.count + 1) → ℂ := Fin.append slowFn (fun _ : Fin 1 => y.1)
  set tail : Fin (1 + S.ordinaryDimension) → ℂ :=
    Fin.append (fun _ : Fin 1 => u) y.2.2.2.2.2
  set z : AdditiveBSlowArguments S := Fin.append amp tail
  have hprof : ∀ i : Fin (S.slow.count + 1),
      z (Fin.castAdd (1 + S.ordinaryDimension) i) = amp i := by
    intro i
    simp [z, Fin.append_left]
  have hord : ∀ t : Fin S.ordinaryDimension,
      z (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 t)) = y.2.2.2.2.2 t := by
    intro t
    simp [z, tail, Fin.append_right]
  have hstate : z (Fin.natAdd (S.slow.count + 1)
      (Fin.castAdd S.ordinaryDimension (0 : Fin 1))) = u := by
    simp [z, tail, Fin.append_right, Fin.append_left]
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · funext i
        simp only [additiveBSlowPoint, passagePointB]
        induction i using Fin.addCases with
        | left k =>
          rw [Fin.append_left, Fin.append_left, hprof]
        | right t =>
          rw [Fin.append_right, Fin.append_right, hord]
  · simp only [additiveBSlowPoint, passagePointB, hstate]

set_option maxHeartbeats 4000000 in
private lemma ros_triple_analytic
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S)
    (kind : Bool) (m : Fin S.left.count → ℕ) (j : ℕ) :
    AnalyticOnNhd ℂ
      (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
        let y := additiveBComplexBounded C p.2.1
        let U := residualOuterUnit S p.1 y
        U⁻¹ ^ j * A.formal.formalTail kind (.left m) 0 j
          (residualOuterFormalArguments S p.1 y (p.2.2 0),
            fun i => y.2.2.2.1 i * U ^ ((S.rightPower i : ℚ) : ℂ)))
      (Metric.ball (0 : Fin 5 → ℂ) (6 * additiveBChargeRadius (additiveBDenominator S)) ×ˢ
        additiveBChargeRoom C
          (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
            (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
          (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)) ×ˢ
        Metric.ball (fun _ : Fin 1 => (S.stateCenter : ℂ)) (residualStateRadius A)) := by
  intro p0 hp0
  have hζ : p0.1 ∈ Metric.ball (0 : Fin 5 → ℂ)
      (6 * additiveBChargeRadius (additiveBDenominator S)) := hp0.1
  have hw : p0.2.1 ∈ additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)) := hp0.2.1
  have hu : p0.2.2 ∈ Metric.ball (fun _ : Fin 1 => (S.stateCenter : ℂ))
      (residualStateRadius A) := hp0.2.2
  have hy := hw
  simp only [additiveBChargeRoom, additiveBBoundedBox, Set.mem_setOf_eq] at hy
  obtain ⟨hδ, hχ, -, hright, -, hη⟩ := hy
  have hrad : 0 < residualStateRadius A := by
    unfold residualStateRadius
    linarith [A.formal.ordinaryRadius_positive]
  have hu0 : ‖p0.2.2 0 - (S.stateCenter : ℂ)‖ < residualStateRadius A := by
    have hn : ‖p0.2.2 - (fun _ : Fin 1 => (S.stateCenter : ℂ))‖ < residualStateRadius A := by
      rwa [Metric.mem_ball, dist_eq_norm] at hu
    exact (pi_norm_lt_iff hrad).1 hn 0
  have hkey := ros_on_polydisc P hc' hcc hζ hδ hχ hright hη hu0
  dsimp only at hkey
  obtain ⟨hU8, hne, hslit, hmem, hbox, hfast⟩ := hkey
  set d : ℕ := additiveBDenominator S
  have hfst : AnalyticAt ℂ (fun q : ComplexSpace a × ComplexSpace 1 => q.1) p0.2 :=
    analyticAt_fst
  have hsnd : AnalyticAt ℂ
      (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 => p.2) p0 :=
    analyticAt_snd
  have hwAn : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
      p.2.1) p0 := hfst.comp hsnd
  have hY : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
      additiveBComplexBounded C p.2.1) p0 :=
    AnalyticAt.comp_of_eq (ros_bounded_analytic C p0.2.1 (Set.mem_univ _)) hwAn rfl
  have hY1 : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
      (additiveBComplexBounded C p.2.1).1) p0 :=
    analyticAt_fst.comp hY
  have hZ0 : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 => p.1 0) p0 :=
    (ros_coord (0 : Fin 5)).comp analyticAt_fst
  have hZ1 : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 => p.1 1) p0 :=
    (ros_coord (1 : Fin 5)).comp analyticAt_fst
  have hΦ : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
      ((1 : ℂ), (additiveBComplexBounded C p.2.1).1 * p.1 0 ^ d,
        1 - (additiveBComplexBounded C p.2.1).1 * p.1 0 ^ (d - 1) * p.1 1)) p0 :=
    analyticAt_const.prod ((hY1.mul (hZ0.pow d)).prod
      (analyticAt_const.sub ((hY1.mul (hZ0.pow (d - 1))).mul hZ1)))
  have hUan : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
      residualOuterUnit S p.1 (additiveBComplexBounded C p.2.1)) p0 :=
    AnalyticAt.comp (g := inverseAction) (inverseAction_spec.1 _ hmem) hΦ
  have hinv : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
      (residualOuterUnit S p.1 (additiveBComplexBounded C p.2.1))⁻¹) p0 :=
    hUan.inv hne
  have hYj : ∀ t : Fin S.slow.count, AnalyticAt ℂ
      (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
        (additiveBComplexBounded C p.2.1).2.1 t) p0 := fun t =>
    (ros_coord t).comp (analyticAt_fst.comp (analyticAt_snd.comp hY))
  have hYr : ∀ t : Fin S.right.count, AnalyticAt ℂ
      (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
        (additiveBComplexBounded C p.2.1).2.2.2.1 t) p0 := fun t =>
    (ros_coord t).comp (analyticAt_fst.comp
      (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp hY))))
  have hYη : ∀ t : Fin S.ordinaryDimension, AnalyticAt ℂ
      (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
        (additiveBComplexBounded C p.2.1).2.2.2.2.2 t) p0 := fun t =>
    (ros_coord t).comp (analyticAt_snd.comp (analyticAt_snd.comp
      (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp hY)))))
  have huAn : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
      p.2.2 0) p0 :=
    (ros_coord 0).comp (analyticAt_snd.comp analyticAt_snd)
  have hargs : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
      residualOuterFormalArguments S p.1 (additiveBComplexBounded C p.2.1) (p.2.2 0)) p0 := by
    refine analyticAt_pi_iff.mpr ?_
    intro i
    induction i using Fin.addCases with
    | left k =>
      induction k using Fin.lastCases with
      | last =>
        have hidx : Fin.castAdd (1 + S.ordinaryDimension) (Fin.last S.slow.count) =
            Fin.castAdd (1 + S.ordinaryDimension) (Fin.natAdd S.slow.count 0) := rfl
        simp only [residualOuterFormalArguments, hidx, Fin.append_left, Fin.append_right]
        exact (hY1.mul (hZ0.pow d)).div hUan hne
      | cast t =>
        have hidx : Fin.castAdd (1 + S.ordinaryDimension) (Fin.castSucc t) =
            Fin.castAdd (1 + S.ordinaryDimension) (Fin.castAdd 1 t) := rfl
        simp only [residualOuterFormalArguments, hidx, Fin.append_left]
        by_cases ht : S.slow.exponent t < 0
        · simp only [ht, ↓reduceIte]
          exact ((hYj t).mul (hUan.cpow analyticAt_const hslit)).mul (hZ0.pow _)
        · simp only [ht, ↓reduceIte]
          exact ((hYj t).mul (hUan.cpow analyticAt_const hslit)).mul analyticAt_const
    | right s =>
      induction s using Fin.addCases with
      | left s0 =>
        fin_cases s0
        simp only [residualOuterFormalArguments, Fin.append_right, Fin.append_left]
        exact huAn
      | right t =>
        simp only [residualOuterFormalArguments, Fin.append_right]
        exact hYη t
  have hfastAn : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
      fun i => (additiveBComplexBounded C p.2.1).2.2.2.1 i *
        (residualOuterUnit S p.1 (additiveBComplexBounded C p.2.1)) ^
          ((S.rightPower i : ℚ) : ℂ)) p0 := by
    refine analyticAt_pi_iff.mpr ?_
    intro i
    exact (hYr i).mul (hUan.cpow analyticAt_const hslit)
  have hpair := hargs.prod hfastAn
  have himg : (residualOuterFormalArguments S p0.1 (additiveBComplexBounded C p0.2.1) (p0.2.2 0),
      fun i => (additiveBComplexBounded C p0.2.1).2.2.2.1 i *
        (residualOuterUnit S p0.1 (additiveBComplexBounded C p0.2.1)) ^
          ((S.rightPower i : ℚ) : ℂ)) ∈
      {y | y.1 ∈ additiveBFormalBox S (4 * A.formal.profileRadius) (4 * A.formal.ordinaryRadius) ∧
        ‖y.2‖ < A.formal.fastRadius} := ⟨hbox, hfast⟩
  exact (hinv.pow j).mul
    (AnalyticAt.comp_of_eq
      ((A.formal.formal_tail_analytic kind (.left m) 0 j) _ himg) hpair rfl)

private lemma ros_triple_bound
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S)
    (kind : Bool) (m : Fin S.left.count → ℕ) (j : ℕ)
    {ζ : Fin 5 → ℂ} {w : ComplexSpace a} {u : ComplexSpace 1}
    (hζ : ζ ∈ Metric.ball (0 : Fin 5 → ℂ)
      (6 * additiveBChargeRadius (additiveBDenominator S)))
    (hw : w ∈ additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    (hu : u ∈ Metric.ball (fun _ : Fin 1 => (S.stateCenter : ℂ)) (residualStateRadius A)) :
    ‖(residualOuterUnit S ζ (additiveBComplexBounded C w))⁻¹ ^ j *
        A.formal.formalTail kind (.left m) 0 j
          (residualOuterFormalArguments S ζ (additiveBComplexBounded C w) (u 0),
            fun i => (additiveBComplexBounded C w).2.2.2.1 i *
              (residualOuterUnit S ζ (additiveBComplexBounded C w)) ^
                ((S.rightPower i : ℚ) : ℂ))‖ ≤
      (2 * max 1 (A.formal.tailConstant kind (.left m) 0)) ^ (j + 1) *
        (j.factorial : ℝ) := by
  set y := additiveBComplexBounded C w
  set U := residualOuterUnit S ζ y
  have hy := hw
  simp only [additiveBChargeRoom, additiveBBoundedBox, Set.mem_setOf_eq] at hy
  obtain ⟨hδ, hχ, -, hright, -, hη⟩ := hy
  have hrad : 0 < residualStateRadius A := by
    unfold residualStateRadius
    linarith [A.formal.ordinaryRadius_positive]
  have hu0 : ‖u 0 - (S.stateCenter : ℂ)‖ < residualStateRadius A := by
    have hn : ‖u - (fun _ : Fin 1 => (S.stateCenter : ℂ))‖ < residualStateRadius A := by
      rwa [Metric.mem_ball, dist_eq_norm] at hu
    exact (pi_norm_lt_iff hrad).1 hn 0
  have hkey := ros_on_polydisc P hc' hcc hζ hδ hχ hright hη hu0
  dsimp only at hkey
  obtain ⟨hU8, -, -, -, hbox, hfast⟩ := hkey
  set G : ℝ := max 1 (A.formal.tailConstant kind (.left m) 0)
  have htail := ros_tail_le A.formal kind (.left m) j hbox hfast
  have hG : A.formal.tailConstant kind (.left m) 0 ^ (j + 1) ≤ G ^ (j + 1) :=
    pow_le_pow_left₀ (A.formal.tailConstant_positive kind (.left m) 0).le (le_max_right _ _) _
  have hx : ‖A.formal.formalTail kind (.left m) 0 j
      (residualOuterFormalArguments S ζ y (u 0),
        fun i => y.2.2.2.1 i * U ^ ((S.rightPower i : ℚ) : ℂ))‖ ≤
      G ^ (j + 1) * (j.factorial : ℝ) :=
    htail.trans (mul_le_mul_of_nonneg_right hG (Nat.cast_nonneg _))
  exact ros_term_bound j (by positivity) hU8 hx

private lemma ros_zeta_le_one (S : AdditiveBSpec) (j : Fin S.slow.count) {q Q : ℂ}
    (hq : q ≠ 0) (hQ : Q ≠ 0) (hqQ : ‖q‖ ≤ ‖Q‖) (hj : S.slow.exponent j < 0) :
    ‖chargeArguments (additiveBDenominator S) q Q 0 ^ residualNegativePower S j‖ ≤ 1 := by
  have hd : additiveBDenominator S ≠ 0 := (additiveBDenominator_pos S).ne'
  rw [ros_zeta0_negpow hq hQ hd (ros_negPower_cast S j hj), Complex.norm_exp]
  set e : ℝ := ((S.slow.exponent j : ℚ) : ℝ)
  have he : e < 0 := by
    simp only [e]
    exact_mod_cast hj
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hlog : 0 ≤ Real.log ‖Q‖ - Real.log ‖q‖ :=
    sub_nonneg.mpr (Real.log_le_log hq0 hqQ)
  have hre : (((S.slow.exponent j : ℚ) : ℂ) *
      (Complex.log Q - Complex.log q)).re = e * (Real.log ‖Q‖ - Real.log ‖q‖) := by
    have hz : ((S.slow.exponent j : ℚ) : ℂ) = (e : ℂ) := by simp [e]
    rw [hz, Complex.mul_re, Complex.sub_re, Complex.log_re, Complex.log_re]
    simp [e, Complex.ofReal_re, Complex.ofReal_im]
  calc Real.exp (((S.slow.exponent j : ℚ) : ℂ) * (Complex.log Q - Complex.log q)).re
      ≤ Real.exp 0 := Real.exp_le_exp.mpr (by rw [hre]; exact mul_nonpos_of_nonpos_of_nonneg he.le hlog)
    _ = 1 := Real.exp_zero

set_option maxHeartbeats 8000000 in
private lemma ros_working
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) {q Q : ℂ} {w : ComplexSpace a} {R : ℝ}
    {v : ComplexSpace 1}
    (hqQ : (q, Q) ∈ additiveWideClockRoom (additiveBChargeTheta0 Pc)
      (additiveBChargeSlope0 S Pc) (additiveBChargeAngle0 Pc) upper)
    (hTQ : 1 < ‖Q‖)
    (hw : w ∈ additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    (hQR : ‖Q‖ ≤ 4 * 2 * R) (hRQ : R ≤ 4 * 2 * ‖Q‖) (hqR : ‖q‖ < 2 * R)
    (hv : v ∈ Metric.ball (fun _ : Fin 1 => (S.stateCenter : ℂ)) (residualStateRadius A)) :
    let d := additiveBDenominator S
    let y := additiveBComplexBounded C w
    let ζ := chargeArguments d q Q
    let U := residualOuterUnit S ζ y
    let W := Hilbert16.AdditiveA.inverseAction (q, y.1, Q)
    let z : AdditiveBSlowArguments S := Fin.append
      (Fin.append
        (fun j : Fin S.slow.count =>
          if 0 < S.slow.exponent j then
            y.2.1 j * Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log Q)
          else y.2.1 j)
        (fun _ : Fin 1 => y.1))
      (Fin.append (fun _ : Fin 1 => v 0) y.2.2.2.2.2)
    let H := fun i : Fin S.right.count => y.2.2.2.1 i * U ^ ((S.rightPower i : ℚ) : ℂ)
    W = Q * U ∧ U ≠ 0 ∧ ‖Q‖ ≤ 2 * ‖W‖ ∧
      T.geometry.threshold < ‖q‖ ∧ 4 * ‖q‖ < 16 * R ∧
      T.geometry.logarithm upper ‖q‖ (16 * R) q = Complex.log q ∧
      T.geometry.logarithm upper ‖q‖ (16 * R) W = Complex.log W ∧
      Complex.log W = Complex.log Q + Complex.log U ∧
      additiveBSlowPoint S q W z = passagePointB S q Q W y (v 0) ∧
      additiveBSlowWorkingPoint T A.formal.profileRadius A.formal.ordinaryRadius upper ‖q‖ (16 * R)
        q W z ∧
      additiveBFormalArguments T.geometry S upper ‖q‖ (16 * R) (passagePointB S q Q W y (v 0)) =
        residualOuterFormalArguments S ζ y (v 0) ∧
      outerRightProfilesB S Q W y.2.2.2.1 = H ∧
      residualOuterFormalArguments S ζ y (v 0) ∈
        additiveBFormalBox S (4 * A.formal.profileRadius) (4 * A.formal.ordinaryRadius) ∧
      ‖H‖ < A.formal.fastRadius := by
  intro d y ζ U W z H
  have hd : 0 < d := additiveBDenominator_pos S
  have hd0 : d ≠ 0 := hd.ne'
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
  set r : ℝ := additiveBChargeRadius d
  set E : ℕ := additiveBRoomExponentBound (additiveBRoomData S)
  set θ₀ : ℝ := additiveBChargeTheta0 Pc
  set α₀ : ℝ := additiveBChargeAngle0 Pc
  set s₀ : ℝ := additiveBChargeSlope0 S Pc
  set G := T.geometry
  have hqre : θ₀ < q.re := hqQ.1
  have h3q : 3 * ‖q‖ < ‖Q‖ := hqQ.2.1
  have hlogS : s₀ * Real.log ‖Q‖ < (Q - q).re := hqQ.2.2.1
  have hsecq : -(α₀ * q.re) < (if upper then q.im else -q.im) := hqQ.2.2.2.1
  have hsecQ : -(α₀ * Q.re) < (if upper then Q.im else -Q.im) := hqQ.2.2.2.2
  have hθ1 : 1 ≤ θ₀ := one_le_additiveBChargeTheta0 Pc
  have hαt : α₀ ≤ G.tilt / 64 := (additiveBChargeAngle0_le_angle Pc).trans Pc.angle_small
  have hα8 : α₀ ≤ 1 / 8 := by
    have : α₀ ≤ 1 / 1024 := min_le_right _ _
    linarith
  have hs1 : 1 ≤ s₀ := by
    have hPs : Pc.slope ≤ s₀ := slope_le_additiveBChargeSlope0 Pc
    have : 1 ≤ Pc.slope := by linarith [Pc.slope_large, Pc.margin_positive]
    linarith
  have hq0 : q ≠ 0 := by
    intro h
    simp [h] at hqre
    linarith
  have hQ0 : Q ≠ 0 := by
    intro h
    simp [h] at hTQ
    linarith
  have hqre0 : 0 < q.re := by linarith [le_max_left (3 : ℝ) Pc.threshold]
  have hQre : 0 < Q.re := by
    have hlogpos : 0 < Real.log ‖Q‖ := Real.log_pos hTQ
    have hdiff : 0 < (Q - q).re := by
      have : 0 < s₀ * Real.log ‖Q‖ := mul_pos (by linarith) hlogpos
      linarith
    rw [Complex.sub_re] at hdiff
    linarith
  have h8Q : ‖Q‖ ≤ 8 * R := by nlinarith
  have hR8 : R ≤ 8 * ‖Q‖ := by nlinarith
  have hR0 : 0 < R := by
    have : 0 < ‖Q‖ := by linarith
    nlinarith
  have hK0 : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hN0 : 0 < ‖Q‖ := by linarith
  have hy := hw
  simp only [additiveBChargeRoom, additiveBBoundedBox, Set.mem_setOf_eq] at hy
  obtain ⟨hδ, hχ, -, hright, -, hη⟩ := hy
  set m0 : ℝ := min (min (min P.profileRadius A.formal.fastRadius) G.tilt)
    (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)
  have hm8 : m0 ≤ 1 / 8 := by
    exact ((min_le_left _ _).trans (min_le_right _ _)).trans G.tilt_small.le
  have hmP : m0 ≤ P.profileRadius :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hmF : m0 ≤ A.formal.fastRadius :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hm0 : 0 ≤ m0 :=
    le_min (le_min (le_min P.profileRadius_positive.le A.formal.fastRadius_positive.le)
      G.tilt_positive.le)
      (mul_nonneg (div_nonneg P.ordinaryRadius_positive.le T.stateRadius_positive.le)
        A.formal.fastRadius_positive.le)
  have hc4096 : c' ≤ 1 / 4096 := hcc.trans (ros_core_le _)
  have hcore : c' * (8 * r) ^ (d * (1 + E)) ≤ 1 / 4096 := by
    simpa [r, d, E] using ros_core_mul hcc
  have hRbig : 2 ≤ 8 * r := by
    have hr_def : r = 16 * (d : ℝ) + 32 := by simp [r, additiveBChargeRadius]
    have hdnn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    rw [hr_def]
    nlinarith [hdnn]
  have hsmallδ := ros_small c' m0 (8 * r) d E hc' hm8 hRbig hd1 hcore hδ
  have hpow1 : (1 : ℝ) ≤ (8 * r) ^ d := one_le_pow₀ (by linarith)
  have hδ64 : ‖y.1‖ < 1 / 64 := by
    have : ‖y.1‖ ≤ ‖y.1‖ * (8 * r) ^ d := le_mul_of_one_le_right (norm_nonneg _) hpow1
    linarith [hsmallδ.1]
  have hδpow : ‖y.1‖ * (8 * r) ^ d < 7 / 131072 := by
    simpa [y] using hsmallδ.1
  have hδ2304 : ‖y.1‖ ≤ 1 / 2304 := by
    have hle : ‖y.1‖ ≤ ‖y.1‖ * (8 * r) ^ d := le_mul_of_one_le_right (norm_nonneg _) hpow1
    have hnum : (7 : ℝ) / 131072 ≤ 1 / 2304 := by norm_num
    exact (hle.trans_lt hδpow).le.trans hnum
  have h36t : 36 * ‖y.1‖ < G.tilt / 30 := by
    have h63 : (63 : ℝ) / 4096 < 1 / 30 := by norm_num
    have hm : m0 ≤ G.tilt := (min_le_left _ _).trans (min_le_right _ _)
    have hδt : ‖y.1‖ < 7 / 4 * ((1 / 4096) * G.tilt) := by
      have h1 : c' * m0 ≤ (1 / 4096) * G.tilt := by
        calc c' * m0 ≤ c' * G.tilt := mul_le_mul_of_nonneg_left hm hc'.le
          _ ≤ (1 / 4096) * G.tilt := mul_le_mul_of_nonneg_right hc4096 G.tilt_positive.le
      nlinarith
    nlinarith [h63, G.tilt_positive]
  have hmem : (q, y.1, Q) ∈ inverseActionRoom :=
    clockRoom_mem_inverseActionRoom hθ1 (by linarith) (additiveBChargeAngle0_pos Pc) hα8 hqQ hδ64
  obtain ⟨hU1, hUeq⟩ := ros_unit_bound hd0 hq0 hQre hqre0 h3q hδ2304
  have hU64 : ‖U - 1‖ ≤ 1 / 64 := by
    have hEq : U = inverseAction (1, y.1 * ζ 0 ^ d,
        1 - y.1 * ζ 0 ^ (d - 1) * ζ 1) := by
      simp [U, residualOuterUnit, d, ζ]
    rw [hEq]
    have hle : ‖y.1‖ ≤ ‖y.1‖ * (8 * r) ^ d := le_mul_of_one_le_right (norm_nonneg _) hpow1
    have h36 : (36 : ℝ) * (7 / 131072) ≤ 1 / 64 := by norm_num
    have hstep : 36 * ‖y.1‖ ≤ 36 * (7 / 131072) := by
      have : ‖y.1‖ ≤ 7 / 131072 := (hle.trans_lt hδpow).le
      nlinarith
    nlinarith [hU1, hstep, h36]
  have hlogs := ros_log_facts hq0 hQre hqre0 hmem.2.2 hU64
  have hWeq : W = Q * U := ros_W_eq hq0 hQ0 hmem (by linarith) hlogs.2 hUeq
  have hU0 : U ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg, norm_one] at hU64
    norm_num at hU64
  have hlogsplit : Complex.log W = Complex.log Q + Complex.log U := by
    rw [hWeq]; exact hlogs.1
  have hUn : 7 / 8 ≤ ‖U‖ := by
    have hsum : ‖U + (1 - U)‖ ≤ ‖U‖ + ‖1 - U‖ := norm_add_le _ _
    have h1 : U + (1 - U) = 1 := by ring
    rw [h1, norm_one, norm_sub_rev] at hsum
    linarith
  have hQW : ‖Q‖ ≤ 2 * ‖W‖ := by
    have hWnorm : ‖W‖ = ‖Q‖ * ‖U‖ := by rw [hWeq, norm_mul]
    have hlow : 7 / 8 * ‖Q‖ ≤ ‖W‖ := by
      rw [hWnorm]
      calc 7 / 8 * ‖Q‖ = ‖Q‖ * (7 / 8) := by ring
        _ ≤ ‖Q‖ * ‖U‖ := mul_le_mul_of_nonneg_left hUn (norm_nonneg _)
    nlinarith
  have hthr : G.threshold < ‖q‖ := by
    have hmax : G.threshold ≤ max 1 G.threshold := le_max_right _ _
    have h1 : max 1 G.threshold < Pc.threshold := Pc.threshold_large
    have h2 : Pc.threshold ≤ θ₀ := threshold_le_additiveBChargeTheta0 Pc
    linarith [hmax, hqre, Complex.re_le_norm q]
  have h4q : 4 * ‖q‖ < 16 * R := by nlinarith
  have hsecq' : -((G.tilt / 64) * q.re) < (if upper then q.im else -q.im) := by
    have := mul_le_mul_of_nonneg_right hαt hqre0.le
    linarith
  have h3N : 3 * ‖q‖ < 8 * R := by linarith
  have hN8 : 0 < 8 * R := by linarith
  have hpolyq := ros_inner_polygon G.factor G.slope G.obstacle G.tilt upper G.factor_large
    G.slope_large G.tilt_positive G.tilt_small G.obstacle_positive G.obstacle_small hqre0
    (K := ‖q‖) (N := 8 * R) rfl h3N hN8 hsecq'
  rw [show 2 * (8 * R) = 16 * R by ring] at hpolyq
  have hlogq : G.logarithm upper ‖q‖ (16 * R) q = Complex.log q :=
    lateral_logarithm_eq_log G upper hthr h4q hpolyq (Or.inl hqre0)
  have hDbound : ‖W - Q‖ ≤ G.tilt * ‖Q‖ / 30 := by
    rw [hWeq, show Q * U - Q = Q * (U - 1) by ring, norm_mul]
    have h1 : ‖Q‖ * ‖U - 1‖ ≤ ‖Q‖ * (36 * ‖y.1‖) :=
      mul_le_mul_of_nonneg_left hU1 (norm_nonneg _)
    have h2 : ‖Q‖ * (36 * ‖y.1‖) ≤ ‖Q‖ * (G.tilt / 30) := by
      exact mul_le_mul_of_nonneg_left h36t.le (norm_nonneg _)
    linarith
  have hsQ : -((G.tilt / 64) * Q.re) < (if upper then Q.im else -Q.im) := by
    have := mul_le_mul_of_nonneg_right hαt hQre.le
    linarith
  have hXQ := ros_sq_identity upper Q
  have hoK : G.obstacle * ‖q‖ ≤ G.tilt / 4 * ‖Q‖ := by
    have h1 := mul_le_mul_of_nonneg_right G.obstacle_small.le hK0.le
    have h2 : ‖q‖ ≤ ‖Q‖ := by linarith
    have h3 : 0 ≤ G.tilt / 4 := by linarith [G.tilt_positive]
    nlinarith
  have hmargQ := ros_margin_real hQre hsQ hXQ hN0 G.tilt_positive G.tilt_small hoK
  have hσW := abs_le.mp (ros_sigma_sub_le upper W Q)
  have hreW : |W.re - Q.re| ≤ ‖W - Q‖ := by
    have := Complex.abs_re_le_norm (W - Q)
    rwa [Complex.sub_re] at this
  have hbudget := ros_margin_budget G.tilt_positive G.tilt_small hN0 (norm_nonneg _) hDbound
  have hp := ros_padding_le_tilt G upper hthr h4q
  have hρ_le : G.padding / 2 * ‖W‖ ≤ G.tilt / 2 * (‖Q‖ + ‖W - Q‖) := by
    have h1 : G.padding / 2 * ‖W‖ ≤ G.tilt / 2 * ‖W‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have h2 : ‖W‖ ≤ ‖Q‖ + ‖W - Q‖ := by
      have := norm_sub_norm_le W Q
      linarith
    nlinarith [norm_nonneg W]
  have hmarg : (1 + G.tilt) * (G.padding / 2 * ‖W‖) ≤
      (if upper then W.im else -W.im) + G.tilt * |W.re| - G.obstacle * ‖q‖ := by
    have h1 : (1 + G.tilt) * (G.padding / 2 * ‖W‖) ≤
        (1 + G.tilt) * (G.tilt / 2 * (‖Q‖ + ‖W - Q‖)) :=
      mul_le_mul_of_nonneg_left hρ_le (by linarith [G.tilt_positive])
    have h3 : G.tilt * (Q.re - ‖W - Q‖) ≤ G.tilt * |W.re| :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self W.re, (abs_le.mp hreW).1]) G.tilt_positive.le
    nlinarith
  have hWρ : ‖W‖ + G.padding / 2 * ‖W‖ ≤ 2 * (8 * R) := by
    have hp16 : G.padding / 2 ≤ 1 / 16 := by linarith [G.tilt_small]
    have htri : ‖W‖ ≤ ‖Q‖ + ‖W - Q‖ := by
      have := norm_sub_norm_le W Q
      linarith
    have hsum : ‖W‖ + G.padding / 2 * ‖W‖ ≤ (17 / 16) * (‖Q‖ + ‖W - Q‖) := by
      have h1 : G.padding / 2 * ‖W‖ ≤ (1 / 16) * ‖W‖ :=
        mul_le_mul_of_nonneg_right hp16 (norm_nonneg _)
      have h2 : ‖W‖ + (1 / 16) * ‖W‖ = (17 / 16) * ‖W‖ := by ring
      have h3 : (17 / 16) * ‖W‖ ≤ (17 / 16) * (‖Q‖ + ‖W - Q‖) :=
        mul_le_mul_of_nonneg_left htri (by norm_num)
      linarith
    have hD : ‖Q‖ + ‖W - Q‖ ≤ ‖Q‖ + G.tilt * ‖Q‖ / 30 := by linarith [hDbound]
    have hsmall : ‖Q‖ + G.tilt * ‖Q‖ / 30 ≤ (241 / 240) * ‖Q‖ := by
      have hmul : G.tilt * ‖Q‖ / 30 ≤ (1 / 8) * ‖Q‖ / 30 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right G.tilt_small.le (norm_nonneg _)) (by norm_num)
      have hnum : (1 / 8) * ‖Q‖ / 30 = (1 / 240) * ‖Q‖ := by ring
      linarith
    have hmid : ‖Q‖ + ‖W - Q‖ ≤ (241 / 240) * ‖Q‖ := hD.trans hsmall
    have hscaled : (17 / 16) * (‖Q‖ + ‖W - Q‖) ≤ (17 / 16) * ((241 / 240) * ‖Q‖) :=
      mul_le_mul_of_nonneg_left hmid (by norm_num)
    have h17 : (17 / 16) * ((241 / 240) * ‖Q‖) ≤ 2 * ‖Q‖ := by
      have hnum : (17 / 16) * (241 / 240) ≤ (2 : ℝ) := by norm_num
      calc (17 / 16) * ((241 / 240) * ‖Q‖) = ((17 / 16) * (241 / 240)) * ‖Q‖ := by ring
        _ ≤ 2 * ‖Q‖ := mul_le_mul_of_nonneg_right hnum (norm_nonneg _)
    have h2Q : 2 * ‖Q‖ ≤ 2 * (8 * R) := by nlinarith [h8Q]
    linarith
  have hWpos : 0 < ‖W‖ := by nlinarith
  have hρpos : 0 < G.padding / 2 * ‖W‖ := mul_pos (by linarith [G.padding_positive]) hWpos
  have hball := ros_ball_polygon G.factor G.slope G.obstacle G.tilt (G.padding / 2 * ‖W‖) upper
    G.factor_large G.slope_large hN8 G.tilt_positive hρpos.le hWρ hmarg
  have hWpoly : W ∈ additivePolygon G.factor G.slope G.obstacle G.tilt ‖q‖ (16 * R) upper := by
    have h := hball (Metric.mem_ball_self hρpos)
    rwa [show 2 * (8 * R) = 16 * R by ring] at h
  have hsideW : 0 < W.re ∨ 0 < (if upper then W.im else -W.im) := by
    by_cases hre : 0 < W.re
    · exact Or.inl hre
    · right
      have hre' : W.re ≤ 0 := not_lt.mp hre
      have hdiff : Q.re - W.re ≤ |W.re - Q.re| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      have ha_le : Q.re ≤ G.tilt * ‖Q‖ / 30 := by linarith [hreW, hDbound, hre', hdiff]
      have hs_big : ‖Q‖ / 2 ≤ (if upper then Q.im else -Q.im) :=
        ros_sigma_big hQre ha_le G.tilt_positive G.tilt_small hN0 hsQ hXQ
      have htN : G.tilt * ‖Q‖ ≤ 1 / 8 * ‖Q‖ :=
        mul_le_mul_of_nonneg_right G.tilt_small.le (norm_nonneg _)
      linarith [hσW.1, hDbound]
  have hlogW : G.logarithm upper ‖q‖ (16 * R) W = Complex.log W :=
    lateral_logarithm_eq_log G upper hthr h4q hWpoly hsideW
  have hpoint : additiveBSlowPoint S q W z = passagePointB S q Q W y (v 0) :=
    ros_slowPoint_eq S q Q W y (v 0)
  have hxE : 72 * ‖y.1‖ * E ≤ 1 / 2 := by
    have hE : ‖y.1‖ * E ≤ ‖y.1‖ * (8 * r) ^ d * E := by
      have : ‖y.1‖ * E * 1 ≤ ‖y.1‖ * E * (8 * r) ^ d :=
        mul_le_mul_of_nonneg_left hpow1 (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
      linarith
    nlinarith [hsmallδ.2]
  have hx : 36 * ‖y.1‖ ≤ 1 / 2 := by nlinarith [hsmallδ.1, hpow1]
  have hx0 : 0 ≤ 36 * ‖y.1‖ := by positivity
  have hxE' : 2 * (36 * ‖y.1‖) * (E : ℝ) ≤ 1 / 2 := by
    have hEq : 2 * (36 * ‖y.1‖) * (E : ℝ) = 72 * ‖y.1‖ * (E : ℝ) := by ring
    linarith [hxE]
  have hUbound : ‖U - 1‖ ≤ 36 * ‖y.1‖ := by
    have hEq : U = inverseAction (1, y.1 * ζ 0 ^ d,
        1 - y.1 * ζ 0 ^ (d - 1) * ζ 1) := by
      simp [U, residualOuterUnit, d, ζ]
    simpa [hEq] using hU1
  have hpowU : ∀ e : ℝ, |e| ≤ (E : ℝ) → ‖U ^ (e : ℂ)‖ ≤ 2 := fun e he =>
    ros_cpow_le_two (x := 36 * ‖y.1‖) hx0 hx hUbound hxE' he
  have hinv : ‖U⁻¹‖ ≤ 8 / 7 := ros_inv_norm (by linarith)
  have hcoreP : m0 * (c' * (8 * r) ^ (d * (1 + E))) ≤ P.profileRadius / 4096 := by
    calc m0 * (c' * (8 * r) ^ (d * (1 + E))) ≤ P.profileRadius * (1 / 4096) :=
          mul_le_mul hmP hcore (mul_nonneg hc'.le (pow_nonneg (by linarith) _))
            P.profileRadius_positive.le
      _ = P.profileRadius / 4096 := by ring
  have htwo : 7 / 2 * (P.profileRadius / 4096) < A.formal.profileRadius := by
    nlinarith [P.profile_inside, P.profileRadius_positive, A.formal.profileRadius_positive]
  have hχsmall : ∀ j : Fin S.slow.count, ‖y.2.1 j‖ < 7 / 4 * (c' * m0) := fun j =>
    lt_of_le_of_lt (norm_le_pi_norm y.2.1 j) hχ
  have hslow_lt : ∀ j : Fin S.slow.count,
      ‖y.2.1 j * U ^ ((S.slow.exponent j : ℚ) : ℂ) *
        (if S.slow.exponent j < 0 then ζ 0 ^ residualNegativePower S j else 1)‖ <
      A.formal.profileRadius := by
    intro j
    have he := hpowU _ (ros_slow_abs S j)
    by_cases hj : S.slow.exponent j < 0
    · have hζ1 := ros_zeta_le_one S j hq0 hQ0 (by linarith : ‖q‖ ≤ ‖Q‖) hj
      simp only [hj, if_true]
      have hle : ‖y.2.1 j * U ^ ((S.slow.exponent j : ℚ) : ℂ) *
          ζ 0 ^ residualNegativePower S j‖ ≤ ‖y.2.1 j‖ * 2 := by
        rw [norm_mul, norm_mul]
        have he' : ‖U ^ ((S.slow.exponent j : ℚ) : ℂ)‖ ≤ 2 := by
          simpa [Complex.ofReal_ratCast] using he
        calc ‖y.2.1 j‖ * ‖U ^ ((S.slow.exponent j : ℚ) : ℂ)‖ *
              ‖ζ 0 ^ residualNegativePower S j‖
            ≤ ‖y.2.1 j‖ * 2 * ‖ζ 0 ^ residualNegativePower S j‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left he' (norm_nonneg _)) (norm_nonneg _)
          _ ≤ ‖y.2.1 j‖ * 2 * 1 :=
              mul_le_mul_of_nonneg_left hζ1
                (mul_nonneg (norm_nonneg _) (by norm_num))
          _ = ‖y.2.1 j‖ * 2 := by ring
      have hlt : ‖y.2.1 j‖ * 2 < A.formal.profileRadius := by
        calc ‖y.2.1 j‖ * 2 < 7 / 4 * (c' * m0) * 2 :=
              mul_lt_mul_of_pos_right (hχsmall j) (by norm_num)
          _ = 7 / 2 * (c' * m0) := by ring
          _ ≤ 7 / 2 * ((1 / 4096) * P.profileRadius) :=
              mul_le_mul_of_nonneg_left
                ((mul_le_mul_of_nonneg_right hc4096 hm0).trans
                  (mul_le_mul_of_nonneg_left hmP (by norm_num : (0 : ℝ) ≤ 1 / 4096)))
                (by norm_num : (0 : ℝ) ≤ 7 / 2)
          _ < A.formal.profileRadius := by
              simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using htwo
      exact hle.trans_lt hlt
    · simp only [hj, if_false, mul_one]
      have hle : ‖y.2.1 j * U ^ ((S.slow.exponent j : ℚ) : ℂ)‖ ≤ ‖y.2.1 j‖ * 2 := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left he (norm_nonneg _)
      have hlt : ‖y.2.1 j‖ * 2 < A.formal.profileRadius := by
        calc ‖y.2.1 j‖ * 2 < 7 / 4 * (c' * m0) * 2 :=
              mul_lt_mul_of_pos_right (hχsmall j) (by norm_num)
          _ = 7 / 2 * (c' * m0) := by ring
          _ ≤ 7 / 2 * ((1 / 4096) * P.profileRadius) :=
              mul_le_mul_of_nonneg_left
                ((mul_le_mul_of_nonneg_right hc4096 hm0).trans
                  (mul_le_mul_of_nonneg_left hmP (by norm_num : (0 : ℝ) ≤ 1 / 4096)))
                (by norm_num : (0 : ℝ) ≤ 7 / 2)
          _ < A.formal.profileRadius := by
              simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using htwo
      exact hle.trans_lt hlt
  have hcorr_lt : ‖y.1 * ζ 0 ^ d / U‖ < A.formal.profileRadius := by
    have hζd : ζ 0 ^ d = q / Q := ros_zeta0_pow hd0 hq0 hQ0
    rw [hζd]
    have hxu : ‖q / Q‖ ≤ 1 := by
      rw [norm_div, div_le_one hN0]
      linarith
    have hle : ‖y.1 * (q / Q) / U‖ ≤ ‖y.1‖ * (8 / 7) := by
      rw [norm_div, norm_mul, div_eq_mul_inv, ← norm_inv]
      calc ‖y.1‖ * ‖q / Q‖ * ‖U⁻¹‖ ≤ ‖y.1‖ * 1 * (8 / 7) := by gcongr
        _ = ‖y.1‖ * (8 / 7) := by ring
    have hlt : ‖y.1‖ * (8 / 7) < A.formal.profileRadius := by
      have h1 : ‖y.1‖ * (8 / 7) < 7 / 4 * (c' * m0) * (8 / 7) :=
        mul_lt_mul_of_pos_right hδ (by norm_num)
      have h2 : 7 / 4 * (c' * m0) * (8 / 7) = 2 * (c' * m0) := by ring
      have h3 : 2 * (c' * m0) ≤ 2 * (P.profileRadius / 4096) := by
        have : c' * m0 ≤ (1 / 4096) * P.profileRadius := by
          calc c' * m0 ≤ (1 / 4096) * m0 := mul_le_mul_of_nonneg_right hc4096 hm0
            _ ≤ (1 / 4096) * P.profileRadius := mul_le_mul_of_nonneg_left hmP (by norm_num)
        linarith
      have h4 : 2 * (P.profileRadius / 4096) < A.formal.profileRadius := by
        nlinarith [P.profile_inside, P.profileRadius_positive, A.formal.profileRadius_positive]
      linarith
    exact hle.trans_lt hlt
  have hprof4 : 0 < 4 * A.formal.profileRadius := by linarith [A.formal.profileRadius_positive]
  have hord4 : 0 < 4 * A.formal.ordinaryRadius := by linarith [A.formal.ordinaryRadius_positive]
  have hrad : 0 < residualStateRadius A := by
    unfold residualStateRadius
    linarith [A.formal.ordinaryRadius_positive]
  have hu0 : ‖v 0 - (S.stateCenter : ℂ)‖ < residualStateRadius A := by
    have hn : ‖v - (fun _ : Fin 1 => (S.stateCenter : ℂ))‖ < residualStateRadius A := by
      rwa [Metric.mem_ball, dist_eq_norm] at hv
    exact (pi_norm_lt_iff hrad).1 hn 0
  have hbox_prof : ‖fun i : Fin (S.slow.count + 1) =>
      residualOuterFormalArguments S ζ y (v 0) (Fin.castAdd (1 + S.ordinaryDimension) i)‖ <
      4 * A.formal.profileRadius := by
    rw [pi_norm_lt_iff hprof4]
    intro i
    induction i using Fin.lastCases with
    | last =>
      rw [show Fin.last S.slow.count = Fin.natAdd S.slow.count 0 from rfl]
      simp only [residualOuterFormalArguments, Fin.append_left, Fin.append_right]
      exact hcorr_lt.trans (by linarith [A.formal.profileRadius_positive])
    | cast j =>
      rw [show Fin.castSucc j = Fin.castAdd 1 j from rfl]
      simp only [residualOuterFormalArguments, Fin.append_left]
      exact (hslow_lt j).trans (by linarith [A.formal.profileRadius_positive])
  have hbox_ord : ‖(fun i : Fin (1 + S.ordinaryDimension) =>
      residualOuterFormalArguments S ζ y (v 0) (Fin.natAdd (S.slow.count + 1) i)) -
        additiveBSlowCenter S‖ < 4 * A.formal.ordinaryRadius := by
    rw [pi_norm_lt_iff hord4]
    intro i
    rw [Pi.sub_apply]
    induction i using Fin.addCases with
    | left s0 =>
      have harg : residualOuterFormalArguments S ζ y (v 0)
          (Fin.natAdd (S.slow.count + 1) (Fin.castAdd S.ordinaryDimension s0)) = v 0 := by
        simp only [residualOuterFormalArguments, Fin.append_right, Fin.append_left]
      have hcenter : additiveBSlowCenter S (Fin.castAdd S.ordinaryDimension s0) =
          (S.stateCenter : ℂ) := by
        simp only [additiveBSlowCenter, Fin.append_left]
      rw [harg, hcenter]
      exact hu0.trans (by unfold residualStateRadius; linarith [A.formal.ordinaryRadius_positive])
    | right t =>
      have harg : residualOuterFormalArguments S ζ y (v 0)
          (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 t)) = y.2.2.2.2.2 t := by
        simp only [residualOuterFormalArguments, Fin.append_right]
      have hcenter : additiveBSlowCenter S (Fin.natAdd 1 t) =
          complexify S.parameterCenter t := by
        simp only [additiveBSlowCenter, Fin.append_right]
      rw [harg, hcenter]
      have hle := norm_le_pi_norm (y.2.2.2.2.2 - complexify S.parameterCenter) t
      rw [Pi.sub_apply] at hle
      have hsmall : ‖y.2.2.2.2.2 - complexify S.parameterCenter‖ < 4 * A.formal.ordinaryRadius := by
        calc ‖y.2.2.2.2.2 - complexify S.parameterCenter‖
            < 7 / 4 * (c' * P.ordinaryRadius) := hη
          _ ≤ 7 / 4 * ((1 / 4096) * P.ordinaryRadius) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hc4096 P.ordinaryRadius_positive.le)
                (by norm_num : (0 : ℝ) ≤ 7 / 4)
          _ < 4 * A.formal.ordinaryRadius := by
              nlinarith [P.ordinary_inside, P.ordinaryRadius_positive, A.formal.ordinaryRadius_positive]
      exact hle.trans_lt hsmall
  have hfast : ‖H‖ < A.formal.fastRadius := by
    rw [pi_norm_lt_iff A.formal.fastRadius_positive]
    intro i
    have he := hpowU _ (ros_right_abs S i)
    have hdi : ‖y.2.2.2.1 i‖ ≤ ‖y.2.2.2.1‖ := norm_le_pi_norm _ i
    have hle : ‖H i‖ ≤ ‖y.2.2.2.1‖ * 2 := by
      rw [norm_mul]
      exact mul_le_mul hdi he (norm_nonneg _) (norm_nonneg _)
    have hlt : ‖y.2.2.2.1‖ * 2 < A.formal.fastRadius := by
      calc ‖y.2.2.2.1‖ * 2 < 7 / 4 * (c' * m0) * 2 := mul_lt_mul_of_pos_right hright (by norm_num)
        _ = 7 / 2 * (c' * m0) := by ring
        _ ≤ 7 / 2 * ((1 / 4096) * A.formal.fastRadius) :=
            mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_right hc4096 hm0).trans
                (mul_le_mul_of_nonneg_left hmF (by norm_num : (0 : ℝ) ≤ 1 / 4096)))
              (by norm_num : (0 : ℝ) ≤ 7 / 2)
        _ < A.formal.fastRadius := by nlinarith [A.formal.fastRadius_positive]
    exact hle.trans_lt hlt
  have hstored_lt : ∀ j : Fin S.slow.count,
      ‖z (Fin.castAdd (1 + S.ordinaryDimension) (Fin.castAdd 1 j)) *
        (if 0 < S.slow.exponent j then
          (Real.rpow (16 * R) (((S.slow.exponent j : ℚ) : ℝ)) : ℂ) else 1)‖ <
      A.formal.profileRadius := by
    intro j
    have hzj : z (Fin.castAdd (1 + S.ordinaryDimension) (Fin.castAdd 1 j)) =
        (if 0 < S.slow.exponent j then
          y.2.1 j * Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log Q)
        else y.2.1 j) := by
      dsimp only [z]
      rw [Fin.append_left, Fin.append_left]
    rw [hzj]
    by_cases hpos : 0 < S.slow.exponent j
    · simp only [hpos, if_true]
      have hle := ros_pos_norm (χ := y.2.1 j) hpos hQ0 hR0 hR8
      have habs := ros_slow_abs S j
      have he0 : 0 ≤ ((S.slow.exponent j : ℚ) : ℝ) := by exact_mod_cast hpos.le
      have heE : ((S.slow.exponent j : ℚ) : ℝ) ≤ (E : ℝ) := by
        rwa [abs_of_nonneg he0] at habs
      have h128 := ros_128_le S he0 heE
      have hpow : 0 < (128 : ℝ) ^ ((S.slow.exponent j : ℚ) : ℝ) :=
        Real.rpow_pos_of_pos (by norm_num) _
      have hstep : ‖y.2.1 j‖ * (128 : ℝ) ^ ((S.slow.exponent j : ℚ) : ℝ) <
          7 / 4 * (c' * m0) * (8 * r) ^ (d * (1 + E)) := by
        calc ‖y.2.1 j‖ * (128 : ℝ) ^ ((S.slow.exponent j : ℚ) : ℝ)
            < 7 / 4 * (c' * m0) * (128 : ℝ) ^ ((S.slow.exponent j : ℚ) : ℝ) :=
              mul_lt_mul_of_pos_right (hχsmall j) hpow
          _ ≤ 7 / 4 * (c' * m0) * (8 * r) ^ (d * (1 + E)) :=
              mul_le_mul_of_nonneg_left h128 (by positivity)
      have hlt : 7 / 4 * (c' * m0) * (8 * r) ^ (d * (1 + E)) < A.formal.profileRadius := by
        calc 7 / 4 * (c' * m0) * (8 * r) ^ (d * (1 + E))
            = 7 / 4 * (m0 * (c' * (8 * r) ^ (d * (1 + E)))) := by ring
          _ ≤ 7 / 4 * (P.profileRadius / 4096) :=
              mul_le_mul_of_nonneg_left hcoreP (by norm_num)
          _ < A.formal.profileRadius := by
              nlinarith [P.profile_inside, P.profileRadius_positive, A.formal.profileRadius_positive]
      exact hle.trans_lt (hstep.trans hlt)
    · have hneg : S.slow.exponent j < 0 := lt_of_le_of_ne (not_lt.mp hpos) (S.slow.nonzero j)
      simp only [hpos, hneg, if_false, mul_one]
      calc ‖y.2.1 j‖ < 7 / 4 * (c' * m0) := hχsmall j
        _ ≤ 7 / 4 * ((1 / 4096) * P.profileRadius) :=
            mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_right hc4096 hm0).trans
                (mul_le_mul_of_nonneg_left hmP (by norm_num : (0 : ℝ) ≤ 1 / 4096)))
              (by norm_num : (0 : ℝ) ≤ 7 / 4)
        _ < A.formal.profileRadius := by
            nlinarith [P.profile_inside, P.profileRadius_positive, A.formal.profileRadius_positive]
  have hδ_lt : ‖y.1‖ < A.formal.profileRadius := by
    calc ‖y.1‖ < 7 / 4 * (c' * m0) := hδ
      _ ≤ 7 / 4 * ((1 / 4096) * P.profileRadius) :=
          mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_right hc4096 hm0).trans
              (mul_le_mul_of_nonneg_left hmP (by norm_num : (0 : ℝ) ≤ 1 / 4096)))
            (by norm_num : (0 : ℝ) ≤ 7 / 4)
      _ < A.formal.profileRadius := by
          nlinarith [P.profile_inside, P.profileRadius_positive, A.formal.profileRadius_positive]
  have hrad_prof : ‖fun i : Fin (S.slow.count + 1) => z (Fin.castAdd (1 + S.ordinaryDimension) i) *
      (if 0 < additiveSlowWeight S.slow i then
        (Real.rpow (16 * R) ((additiveSlowWeight S.slow i : ℝ)) : ℂ) else 1)‖ <
      A.formal.profileRadius := by
    rw [pi_norm_lt_iff A.formal.profileRadius_positive]
    intro i
    induction i using Fin.lastCases with
    | last =>
      rw [show Fin.last S.slow.count = Fin.natAdd S.slow.count 0 from rfl]
      have hzc : z (Fin.castAdd (1 + S.ordinaryDimension) (Fin.natAdd S.slow.count 0)) = y.1 := by
        dsimp only [z]
        rw [Fin.append_left, Fin.append_right]
      have hwt : additiveSlowWeight S.slow (Fin.natAdd S.slow.count (0 : Fin 1)) = -1 := by
        simp [additiveSlowWeight]
      rw [hzc, hwt]
      simp only [show ¬ (0 < (-1 : ℚ)) by norm_num, if_false, mul_one]
      exact hδ_lt
    | cast j =>
      rw [show Fin.castSucc j = Fin.castAdd 1 j from rfl]
      have hwt : additiveSlowWeight S.slow (Fin.castAdd 1 j) = S.slow.exponent j := by
        simp [additiveSlowWeight]
      rw [hwt]
      exact hstored_lt j
  have hrad_ord : ‖(fun i : Fin (1 + S.ordinaryDimension) =>
      z (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S‖ < A.formal.ordinaryRadius := by
    rw [pi_norm_lt_iff A.formal.ordinaryRadius_positive]
    intro i
    rw [Pi.sub_apply]
    induction i using Fin.addCases with
    | left s0 =>
      have harg : z (Fin.natAdd (S.slow.count + 1) (Fin.castAdd S.ordinaryDimension s0)) = v 0 := by
        dsimp only [z]
        rw [Fin.append_right, Fin.append_left]
      have hcenter : additiveBSlowCenter S (Fin.castAdd S.ordinaryDimension s0) =
          (S.stateCenter : ℂ) := by
        simp only [additiveBSlowCenter, Fin.append_left]
      rw [harg, hcenter]
      exact hu0.trans (by unfold residualStateRadius; linarith [A.formal.ordinaryRadius_positive])
    | right t =>
      have harg : z (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 t)) = y.2.2.2.2.2 t := by
        dsimp only [z]
        rw [Fin.append_right, Fin.append_right]
      have hcenter : additiveBSlowCenter S (Fin.natAdd 1 t) =
          complexify S.parameterCenter t := by
        simp only [additiveBSlowCenter, Fin.append_right]
      rw [harg, hcenter]
      have hle := norm_le_pi_norm (y.2.2.2.2.2 - complexify S.parameterCenter) t
      rw [Pi.sub_apply] at hle
      have hsmall : ‖y.2.2.2.2.2 - complexify S.parameterCenter‖ < A.formal.ordinaryRadius := by
        calc ‖y.2.2.2.2.2 - complexify S.parameterCenter‖
            < 7 / 4 * (c' * P.ordinaryRadius) := hη
          _ ≤ 7 / 4 * ((1 / 4096) * P.ordinaryRadius) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hc4096 P.ordinaryRadius_positive.le)
                (by norm_num : (0 : ℝ) ≤ 7 / 4)
          _ < A.formal.ordinaryRadius := by
              nlinarith [P.ordinary_inside, P.ordinaryRadius_positive, A.formal.ordinaryRadius_positive]
      exact hle.trans_lt hsmall
  have hTprof : ‖fun i : Fin (S.slow.count + 1) =>
      (additiveBSlowPoint S q W z).1.2.2 (Fin.castAdd S.ordinaryDimension i) *
        (if 0 < additiveSlowWeight S.slow i then
          (Real.rpow (16 * R) ((additiveSlowWeight S.slow i : ℝ)) : ℂ) else 1)‖ <
      T.profileRadius := by
    rw [pi_norm_lt_iff T.profileRadius_positive]
    intro i
    have hcoord : (additiveBSlowPoint S q W z).1.2.2 (Fin.castAdd S.ordinaryDimension i) =
        z (Fin.castAdd (1 + S.ordinaryDimension) i) := by
      dsimp only [additiveBSlowPoint]
      rw [Fin.append_left]
    rw [hcoord]
    have hsmall : ‖z (Fin.castAdd (1 + S.ordinaryDimension) i) *
        (if 0 < additiveSlowWeight S.slow i then
          (Real.rpow (16 * R) ((additiveSlowWeight S.slow i : ℝ)) : ℂ) else 1)‖ <
        A.formal.profileRadius := (pi_norm_lt_iff A.formal.profileRadius_positive).1 hrad_prof i
    exact hsmall.trans (by linarith [A.formal.profileRoom])
  have hTord : ‖(fun i : Fin S.ordinaryDimension =>
      (additiveBSlowPoint S q W z).1.2.2 (Fin.natAdd (S.slow.count + 1) i)) -
        complexify S.parameterCenter‖ < T.parameterRadius := by
    rw [pi_norm_lt_iff T.parameterRadius_positive]
    intro t
    rw [Pi.sub_apply]
    have hcoord : (additiveBSlowPoint S q W z).1.2.2 (Fin.natAdd (S.slow.count + 1) t) =
        z (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 t)) := by
      dsimp only [additiveBSlowPoint]
      rw [Fin.append_right]
    have hzη : z (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 t)) = y.2.2.2.2.2 t := by
      dsimp only [z]
      rw [Fin.append_right, Fin.append_right]
    rw [hcoord, hzη]
    have hle := norm_le_pi_norm (y.2.2.2.2.2 - complexify S.parameterCenter) t
    rw [Pi.sub_apply] at hle
    have hsmall : ‖y.2.2.2.2.2 - complexify S.parameterCenter‖ < T.parameterRadius := by
      calc ‖y.2.2.2.2.2 - complexify S.parameterCenter‖
          < 7 / 4 * (c' * P.ordinaryRadius) := hη
        _ ≤ 7 / 4 * ((1 / 4096) * P.ordinaryRadius) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hc4096 P.ordinaryRadius_positive.le)
              (by norm_num : (0 : ℝ) ≤ 7 / 4)
        _ < T.parameterRadius := by
            have hord : 8 * A.formal.ordinaryRadius < T.parameterRadius :=
              lt_of_lt_of_le A.formal.ordinaryRoom (min_le_left _ _)
            nlinarith [P.ordinary_inside, P.ordinaryRadius_positive, A.formal.ordinaryRadius_positive]
    exact hle.trans_lt hsmall
  have hstate_eq : (additiveBSlowPoint S q W z).2 = v 0 := by
    simp only [additiveBSlowPoint, z, Fin.append_right, Fin.append_left]
  have hstate : ‖(additiveBSlowPoint S q W z).2 - (S.stateCenter : ℂ)‖ < T.stateRadius := by
    rw [hstate_eq]
    have hord : 8 * A.formal.ordinaryRadius < T.stateRadius :=
      lt_of_lt_of_le A.formal.ordinaryRoom (min_le_right _ _)
    unfold residualStateRadius at hu0
    linarith
  have hinner : q ∈ G.innerRoom upper ‖q‖ (16 * R) := by
    refine ⟨hpolyq, ?_, ?_⟩
    · show ‖q‖ / 2 < ‖q‖
      linarith
    · show ‖q‖ < 2 * ‖q‖
      linarith
  have hdom : W ∈ G.domain upper ‖q‖ (16 * R) := by
    unfold AdditiveLateralGeometry.domain additiveExtendedPolygon
    exact Or.inl (Or.inl hWpoly)
  have hparam : (additiveBSlowPoint S q W z).1.2.2 ∈
      radialProfileBox S.slow (complexify S.parameterCenter) T.profileRadius T.parameterRadius
        (16 * R) := by
    unfold radialProfileBox
    exact ⟨hTprof, hTord⟩
  have hball16 := hball
  rw [show 2 * (8 * R) = 16 * R by ring] at hball16
  have hwork : additiveBSlowWorkingPoint T A.formal.profileRadius A.formal.ordinaryRadius upper
      ‖q‖ (16 * R) q W z := by
    refine ⟨?_, ?_, hball16⟩
    · refine ⟨hinner, hdom, hparam, hstate⟩
    · refine ⟨hrad_prof, hrad_ord⟩
  have hformal := ros_formal_eq G S upper (16 * R) y W (v 0) hq0 hQ0 hd0 hU0 hlogq hlogW
    hlogsplit hWeq
  have hprofiles : outerRightProfilesB S Q W y.2.2.2.1 = H := by
    funext i
    simp only [outerRightProfilesB, H]
    rw [hlogsplit]
    have hsub : Complex.log Q + Complex.log U - Complex.log Q = Complex.log U := by ring
    rw [hsub, Complex.cpow_def_of_ne_zero hU0, mul_comm (↑(S.rightPower i)) (Complex.log U)]
  exact ⟨hWeq, hU0, hQW, hthr, h4q, hlogq, hlogW, hlogsplit, hpoint, hwork, hformal, hprofiles,
    ⟨hbox_prof, hbox_ord⟩, hfast⟩

set_option maxHeartbeats 8000000 in
/-- The fixed-left tail `m` at the actual outer endpoint `W = inverseAction (q, δ, Q)` of the dummy flow (moduli `(‖q‖, 16 R)`, clock `q`,
right fast variables the outer right profiles `d (W/Q)^ν`), with the state `v` free in the state room, is the optimal `Q⁻¹` truncation of
an anchor-free outer series with one slot (the state), up to `e^{-c ‖Q‖}`, uniformly in the state.
Proof sketch (as `AdditiveA.exists_slowChargeOuterEndpoint` / `exists_slowChargeOuter_of_endpoint`). `W = Q U'`
(`U' = residualOuterUnit S ζ y` at the actual charge arguments ζ), `L(W) = log W` on the principal side, so `exp (-L(W))^j = Q⁻¹^j U'^{-j}`.
`outer j q ζ w v := U'^{-j} · A.formal.formalTail kind (.left m) 0 j (residualOuterFormalArguments S ζ y v, d U'^ν)` (independent of `q`),
`outerFormal j k := if k = 0 then outer j else 0` (so `outer_formal` is exact), `formalRadius := 6 r`, centre the constant state centre,
radius `residualStateRadius A`; analytic and Gevrey on `ζ ∈ ball 0 (6 r)` (`A.formal.formal_tail_analytic`, `formal_tail_gevrey`; `U'` analytic
with `‖U' - 1‖ ≤ 1/8`: `δ ζ₀^d` tiny by the core fraction; the formal arguments in the formal box: `χ U'^e`, `χ U'^e ζ₀^{d|e|}` and
`δ ζ₀^d / U'` below `4 A.formal.profileRadius`, the state within `4 A.formal.ordinaryRadius`; `‖d U'^ν‖ < A.formal.fastRadius`). Link:
`A.formal.lateral_remainder kind (.left m) 0 0` at the working point `W` (the slow point at the clock `q`, endpoint `W`, the actual
amplitudes and state `v`: in the parameter domain of `(‖q‖, 16 R)` above the passage cut (as in `dummyFlow_regular`), the radial box at `16 R`
(`|χ| (16 R/‖Q‖)^e ≤ |χ| 128^e`), the padding ball), summed over the tail (`A.formal.actual_tail_sum`): `≤ K^{J+1} J! ‖W‖^{-J}`, and at the
actual arguments the formal arguments at `W` are `residualOuterFormalArguments S ζ y v` (`lateralSlowProfiles` at `(q, W, a)`: `χ Q^{-e} W^e =
χ U'^e`, `χ (W/q)^e = χ U'^e (Q/q)^e = χ U'^e ζ₀^{-d e}` for `e < 0`, `δ q / W = δ ζ₀^d / U'`); in the window `J ≤ p ‖Q‖` this is `≤ C e^{-c ‖Q‖}`.
Source: `06-additive.tex:285–316,1079–1089,1162–1196`. -/
theorem exists_residualOuterSlot
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) (kind : Bool) (m : Fin S.left.count → ℕ) :
    let d := additiveBDenominator S
    let r := additiveBChargeRadius d
    let θ₀ := additiveBChargeTheta0 Pc
    let α₀ := additiveBChargeAngle0 Pc
    let room := additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    let s₀ := additiveBChargeSlope0 S Pc
    ∃ O : SlowChargeOuterSlots 1 r θ₀ α₀ room upper,
      O.center = (fun _ => (S.stateCenter : ℂ)) ∧ O.radius = residualStateRadius A ∧
      ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
        ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
        ∃ T₀ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
        ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T₀ < ‖Q‖ →
          ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
          ∀ v ∈ Metric.ball O.center O.radius,
          ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
            ‖T.leftTail kind m upper ‖q‖ (16 * R)
                (passagePointB S q Q (Hilbert16.AdditiveA.inverseAction (q, (additiveBComplexBounded C w).1, Q))
                  (additiveBComplexBounded C w) (v 0))
                (outerRightProfilesB S Q (Hilbert16.AdditiveA.inverseAction (q, (additiveBComplexBounded C w).1, Q))
                  (additiveBComplexBounded C w).2.2.2.1) -
              ∑ j ∈ Finset.range J, O.outer j q (chargeArguments d q Q) w v * Q⁻¹ ^ j‖ ≤
              constant * Real.exp (-(decay * ‖Q‖)) := by
  intro d r θ₀ α₀ room s₀
  have hr : 0 < r := additiveBChargeRadius_pos d
  have h26 : 2 * r ≤ 6 * r := by linarith
  let Gv : ℝ := max 1 (A.formal.tailConstant kind (.left m) 0)
  have hG1 : 1 ≤ Gv := le_max_left _ _
  have h2G : 0 ≤ 2 * Gv := by linarith
  have hrad : 0 < residualStateRadius A := by
    unfold residualStateRadius
    linarith [A.formal.ordinaryRadius_positive]
  let center : ComplexSpace 1 := fun _ => (S.stateCenter : ℂ)
  let F : ℕ → (Fin 5 → ℂ) → ComplexSpace a → ComplexSpace 1 → ℂ := fun j ζ w u =>
    let y := additiveBComplexBounded C w
    let U := residualOuterUnit S ζ y
    U⁻¹ ^ j * A.formal.formalTail kind (.left m) 0 j
      (residualOuterFormalArguments S ζ y (u 0),
        fun i => y.2.2.2.1 i * U ^ ((S.rightPower i : ℚ) : ℂ))
  have hAnal := ros_triple_analytic P hc' hcc C kind m
  have hsub : AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 => (p.2.1, p.2.2.1, p.2.2.2))
      Set.univ :=
    (analyticOnNhd_fst.comp analyticOnNhd_snd (Set.mapsTo_univ _ _)).prod
      ((analyticOnNhd_fst.comp
          (analyticOnNhd_snd.comp analyticOnNhd_snd (Set.mapsTo_univ _ _))
          (Set.mapsTo_univ _ _)).prod
        (analyticOnNhd_snd.comp
          (analyticOnNhd_snd.comp analyticOnNhd_snd (Set.mapsTo_univ _ _))
          (Set.mapsTo_univ _ _)))
  have hOa : ∀ j, AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 => F j p.2.1 p.2.2.1 p.2.2.2)
      (additiveInnerRoom θ₀ α₀ upper ×ˢ Metric.ball 0 (2 * r) ×ˢ room ×ˢ
        Metric.ball center (residualStateRadius A)) := by
    intro j
    have hfun : (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
          F j p.2.1 p.2.2.1 p.2.2.2) =
        (fun q : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
          let y := additiveBComplexBounded C q.2.1
          let U := residualOuterUnit S q.1 y
          U⁻¹ ^ j * A.formal.formalTail kind (.left m) 0 j
            (residualOuterFormalArguments S q.1 y (q.2.2 0),
              fun i => y.2.2.2.1 i * U ^ ((S.rightPower i : ℚ) : ℂ))) ∘
        (fun p => (p.2.1, p.2.2.1, p.2.2.2)) := by
      funext p; rfl
    rw [hfun]
    refine (hAnal j).comp (hsub.mono (subset_univ _)) ?_
    intro p hp
    exact ⟨Metric.ball_subset_ball h26 hp.2.1, hp.2.2.1, hp.2.2.2⟩
  have hFb : ∀ (j : ℕ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) (u : ComplexSpace 1),
      ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (6 * r) → w ∈ room →
        u ∈ Metric.ball center (residualStateRadius A) →
        ‖F j ζ w u‖ ≤ (2 * Gv) ^ (j + 1) * (j.factorial : ℝ) := by
    intro j ζ w u hζ hw hu
    simpa [F, Gv] using ros_triple_bound P hc' hcc C kind m j hζ hw hu
  have hOb : ∀ (j : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) (u : ComplexSpace 1),
      q ∈ additiveInnerRoom θ₀ α₀ upper → ζ ∈ Metric.ball 0 (2 * r) → w ∈ room →
        u ∈ Metric.ball center (residualStateRadius A) →
        ‖F j ζ w u‖ ≤ (2 * Gv) ^ (j + 1) * (j.factorial : ℝ) :=
    fun j _ ζ w u _ hζ hw hu => hFb j ζ w u (Metric.ball_subset_ball h26 hζ) hw hu
  have hOF : ∀ j k, AnalyticOnNhd ℂ
      (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
        if k = 0 then F j p.1 p.2.1 p.2.2 else 0)
      (Metric.ball (0 : Fin 5 → ℂ) (6 * r) ×ˢ room ×ˢ Metric.ball center (residualStateRadius A)) := by
    intro j k
    by_cases hk : k = 0
    · subst hk
      intro p hp
      simpa [F] using hAnal j p hp
    · simp only [hk, ite_false]
      exact analyticOnNhd_const
  have hOFb : ∀ (j k : ℕ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) (u : ComplexSpace 1),
      ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (6 * r) → w ∈ room →
        u ∈ Metric.ball center (residualStateRadius A) →
        ‖if k = 0 then F j ζ w u else 0‖ ≤
          (2 * Gv) ^ (j + k + 1) * (j.factorial : ℝ) * (k.factorial : ℝ) := by
    intro j k ζ w u hζ hw hu
    by_cases hk : k = 0
    · subst hk
      simpa [Nat.factorial_zero, zero_add, mul_one] using hFb j ζ w u hζ hw hu
    · simp only [hk, ite_false, norm_zero]
      positivity
  have hOFo : ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ (j : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) (u : ComplexSpace 1),
        q ∈ additiveInnerRoom θ₀ α₀ upper → ζ ∈ Metric.ball 0 (2 * r) → w ∈ room →
          u ∈ Metric.ball center (residualStateRadius A) →
          ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
            ‖F j ζ w u - ∑ k ∈ Finset.range J, (if k = 0 then F j ζ w u else 0) * q⁻¹ ^ k‖ ≤
              constant * (2 * Gv) ^ (j + 1) * (j.factorial : ℝ) * Real.exp (-(decay * ‖q‖)) := by
    refine ⟨1, one_pos, fun proportion hp _ => ⟨1, 1, one_pos, one_pos, ?_⟩⟩
    intro j q ζ w u _ hζ hw hu J h1 h2
    rcases Nat.eq_zero_or_pos J with rfl | hJ
    · have h1' : proportion * ‖q‖ ≤ 0 := by simpa using h1
      have hq0 : ‖q‖ = 0 := by nlinarith [norm_nonneg q]
      have hb := hFb j ζ w u (Metric.ball_subset_ball h26 hζ) hw hu
      rw [Finset.range_zero, Finset.sum_empty, sub_zero, hq0, mul_zero, neg_zero, Real.exp_zero,
        mul_one, one_mul]
      exact hb
    · obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
      have hsum : ∑ k ∈ Finset.range (J' + 1), (if k = 0 then F j ζ w u else 0) * q⁻¹ ^ k =
          F j ζ w u := by
        rw [Finset.sum_range_succ']
        simp
      rw [hsum, sub_self, norm_zero]
      positivity
  refine ⟨{
    center := center
    radius := residualStateRadius A
    radius_pos := hrad
    outer := fun j _ ζ w u => F j ζ w u
    outerFormal := fun j k ζ w u => if k = 0 then F j ζ w u else 0
    formalRadius := 6 * r
    formalRadius_gt := by linarith
    gevrey := 2 * Gv
    one_le_gevrey := by linarith
    outer_analytic := hOa
    outer_bound := hOb
    outerFormal_analytic := hOF
    outerFormal_bound := hOFb
    outer_formal := hOFo }, rfl, rfl, ?_⟩
  obtain ⟨K₀, c₀, M, hK₀, hc₀, hMnn, hMsum, hMle, hrem⟩ :=
    A.formal.lateral_remainder kind (.left m) 0 0
  refine ⟨min (c₀ / 2) (1 / (4 * K₀)),
    lt_min (by linarith) (div_pos one_pos (mul_pos (by norm_num) hK₀)), ?_⟩
  intro proportion hp hple
  obtain ⟨hpc, hpk⟩ := le_min_iff.mp hple
  refine ⟨1, Real.log 2 * proportion / 2, K₀,
    div_pos (mul_pos (Real.log_pos one_lt_two) hp) two_pos, hK₀, ?_⟩
  intro q Q hqQ hTQ w hw R hQR hRQ hqR v hv J hJlo hJhi
  set y := additiveBComplexBounded C w with hy
  set ζ := chargeArguments d q Q with hζ
  set U := residualOuterUnit S ζ y with hU
  set W := inverseAction (q, y.1, Q) with hW
  set z : AdditiveBSlowArguments S := Fin.append
    (Fin.append
      (fun j : Fin S.slow.count =>
        if 0 < S.slow.exponent j then
          y.2.1 j * Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log Q)
        else y.2.1 j)
      (fun _ : Fin 1 => y.1))
    (Fin.append (fun _ : Fin 1 => v 0) y.2.2.2.2.2) with hz
  set H := fun i : Fin S.right.count => y.2.2.2.1 i * U ^ ((S.rightPower i : ℚ) : ℂ) with hH
  have hpack := ros_working P hc' hcc Pc C upper hqQ hTQ hw hQR hRQ hqR hv
  dsimp only at hpack
  simp only [← hy, ← hζ, ← hU, ← hW, ← hz, ← hH] at hpack
  obtain ⟨hWeq, hU0, hQW, hthr, h4q, hlogq, hlogW, hlogsplit, hpoint, hwork, hformal, hprofiles,
    hbox, hfast⟩ := hpack
  set args : AdditiveBSlowArguments S := residualOuterFormalArguments S ζ y (v 0) with hargs
  set point := passagePointB S q Q W y (v 0) with hpointdef
  set elog : ℂ := Complex.exp (-T.geometry.logarithm upper ‖q‖ (16 * R) W) with helog
  rw [hprofiles]
  have hQ0 : Q ≠ 0 := norm_pos_iff.mp (by linarith : 0 < ‖Q‖)
  have hJ1 : 1 ≤ J := by
    have hpos : 0 < proportion * ‖Q‖ := mul_pos hp (by linarith)
    have h0 : (0 : ℝ) < J := by linarith
    have h0n : 0 < J := by exact_mod_cast h0
    omega
  have hJc : (J : ℝ) ≤ c₀ * ‖W‖ := by
    have h1 : proportion * ‖Q‖ ≤ c₀ / 2 * ‖Q‖ :=
      mul_le_mul_of_nonneg_right hpc (norm_nonneg _)
    have h2 : c₀ / 2 * ‖Q‖ ≤ c₀ / 2 * (2 * ‖W‖) :=
      mul_le_mul_of_nonneg_left hQW (by linarith)
    have h3 : c₀ / 2 * (2 * ‖W‖) = c₀ * ‖W‖ := by ring
    linarith
  have hterm : ∀ j : ℕ, elog ^ j *
      A.formal.formalTail kind (.left m) 0 j (args, H) = F j ζ w v * Q⁻¹ ^ j := by
    intro j
    have hinv : elog = U⁻¹ * Q⁻¹ := by
      rw [helog, hlogW, hWeq, Complex.exp_neg, Complex.exp_log (mul_ne_zero hQ0 hU0), mul_inv_rev]
    have hF : F j ζ w v = U⁻¹ ^ j * A.formal.formalTail kind (.left m) 0 j (args, H) := by
      dsimp only [F]
      rw [← hy, ← hU, ← hargs, hH]
      dsimp only [AdditiveBTailRequest.dimension]
    rw [hinv, mul_pow, hF]
    ring
  have hsumtail : ∑ j ∈ Finset.range J, elog ^ j *
      A.formal.formalTail kind (.left m) 0 j (args, H) =
      ∑ j ∈ Finset.range J, F j ζ w v * Q⁻¹ ^ j :=
    Finset.sum_congr rfl fun j _ => hterm j
  have hact := A.formal.actual_tail_sum kind (.left m) 0 upper ‖q‖ (16 * R) q W z H
    hthr h4q hwork hfast
  rw [hpoint] at hact
  simp only [AdditiveBTailRequest.actual, iteratedDeriv_zero, Prod.mk.eta] at hact
  have hform (j : ℕ) :=
    A.formal.formal_tail_sum kind (.left m) 0 j args H hbox hfast
  have hsumν := hasSum_sum (fun j (_hj : j ∈ Finset.range J) => (hform j).mul_left (elog ^ j))
  have hpartial_eq : ∀ ν : Fin (AdditiveBTailRequest.left m).dimension → ℕ,
      additiveBSlowPartial T A.formal.coefficient ⟨kind, (AdditiveBTailRequest.left m).index ν, 0⟩ J upper ‖q‖ (16 * R)
        point * fastMonomial H ν =
      ∑ j ∈ Finset.range J, elog ^ j *
        (additiveBFormalEntry A.formal.coefficient ⟨kind, (AdditiveBTailRequest.left m).index ν, 0⟩ j args *
          fastMonomial H ν) := by
    intro ν
    rw [additiveBSlowPartial, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hwpt : point.1.2.1 = W := by
      rw [hpointdef]
      rfl
    rw [hwpt, hformal, ← helog]
    ring
  have hpartialSum : HasSum
      (fun ν : Fin (AdditiveBTailRequest.left m).dimension → ℕ =>
        additiveBSlowPartial T A.formal.coefficient ⟨kind, (AdditiveBTailRequest.left m).index ν, 0⟩ J
          upper ‖q‖ (16 * R) point * fastMonomial H ν)
      (∑ j ∈ Finset.range J, elog ^ j * A.formal.formalTail kind (.left m) 0 j (args, H)) := by
    have hEq := funext hpartial_eq
    rw [hEq]
    exact hsumν
  have hdiff := hact.sub hpartialSum
  have hrpow : Real.rpow ‖W‖
      ((radialJetWeight S.slow
        ([] : List (Fin (S.slow.count + 1 + (1 + S.ordinaryDimension)))) : ℝ) - (J : ℝ)) =
      (‖W‖ ^ J)⁻¹ := by
    simp only [radialJetWeight, List.map_nil, List.sum_nil, Rat.cast_zero, zero_sub]
    rw [Real.rpow_eq_pow, Real.rpow_neg (norm_nonneg W), Real.rpow_natCast]
  have hlen : ([] : List (Fin (S.slow.count + 1 + (1 + S.ordinaryDimension)))).length ≤ 0 := by
    simp
  have hcoord : ∀ i, ‖H i‖ ≤ A.formal.fastRadius := fun i =>
    le_of_lt ((pi_norm_lt_iff A.formal.fastRadius_positive).1 hfast i)
  have hle : ∀ ν : Fin (AdditiveBTailRequest.left m).dimension → ℕ,
      ‖T.entry ⟨kind, (AdditiveBTailRequest.left m).index ν, 0⟩ upper ‖q‖ (16 * R) point *
          fastMonomial H ν -
        additiveBSlowPartial T A.formal.coefficient ⟨kind, (AdditiveBTailRequest.left m).index ν, 0⟩ J upper ‖q‖
          (16 * R) point * fastMonomial H ν‖ ≤
      (‖W‖ ^ J)⁻¹ * (M J ν * A.formal.fastRadius ^ additiveFastDegree ν) := by
    intro ν
    rw [← sub_mul]
    have hjet := hrem upper ‖q‖ (16 * R) q W z
      ([] : List (Fin (S.slow.count + 1 + (1 + S.ordinaryDimension)))) J ν
      hthr h4q hlen hJ1 hJc hwork
    dsimp only [complexProfileJet] at hjet
    rw [hpoint] at hjet
    rw [hrpow] at hjet
    have hm := ros_monomial_le A.formal.fastRadius_positive.le hcoord ν
    calc ‖(T.entry ⟨kind, (AdditiveBTailRequest.left m).index ν, 0⟩ upper ‖q‖ (16 * R) point -
          additiveBSlowPartial T A.formal.coefficient ⟨kind, (AdditiveBTailRequest.left m).index ν, 0⟩ J
            upper ‖q‖ (16 * R) point) * fastMonomial H ν‖
        ≤ ‖T.entry ⟨kind, (AdditiveBTailRequest.left m).index ν, 0⟩ upper ‖q‖ (16 * R) point -
            additiveBSlowPartial T A.formal.coefficient ⟨kind, (AdditiveBTailRequest.left m).index ν, 0⟩ J
              upper ‖q‖ (16 * R) point‖ * ‖fastMonomial H ν‖ := norm_mul_le _ _
      _ ≤ (M J ν * (‖W‖ ^ J)⁻¹) * (A.formal.fastRadius ^ additiveFastDegree ν) :=
          mul_le_mul hjet hm (norm_nonneg _)
            (mul_nonneg (hMnn J ν) (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)))
      _ = (‖W‖ ^ J)⁻¹ * (M J ν * A.formal.fastRadius ^ additiveFastDegree ν) := by ring
  have hseries := (hMsum J).hasSum.mul_left ((‖W‖ ^ J)⁻¹)
  have hnorm := hdiff.norm_le_of_bounded hseries hle
  have hfin : ‖T.leftTail kind m upper ‖q‖ (16 * R) point H -
      ∑ j ∈ Finset.range J, elog ^ j * A.formal.formalTail kind (.left m) 0 j (args, H)‖ ≤
      K₀ * Real.exp (-(Real.log 2 * proportion / 2 * ‖Q‖)) := by
    calc ‖T.leftTail kind m upper ‖q‖ (16 * R) point H -
          ∑ j ∈ Finset.range J, elog ^ j * A.formal.formalTail kind (.left m) 0 j (args, H)‖
        ≤ (‖W‖ ^ J)⁻¹ * (∑' ν, M J ν * A.formal.fastRadius ^ additiveFastDegree ν) := hnorm
      _ ≤ (‖W‖ ^ J)⁻¹ * (K₀ ^ (J + 1) * (J.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (hMle J) (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))
      _ = K₀ ^ (J + 1) * (J.factorial : ℝ) * (‖W‖ ^ J)⁻¹ := by ring
      _ ≤ K₀ * Real.exp (-(Real.log 2 * proportion / 2 * ‖Q‖)) :=
          ros_endpoint_remainder hK₀ hp hpk hTQ hQW hJhi hJlo
  rw [hsumtail] at hfin
  exact hfin

end Hilbert16.AdditiveB
