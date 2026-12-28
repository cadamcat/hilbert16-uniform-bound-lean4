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
/-! # The outer formal arguments in the room of the common primitives -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The natural power `d |e|` carried by a negative slow exponent `e` is at most `d E` when `-e ≤ E`,
`d` the common denominator of the slow exponents. -/
private lemma outerNegativePower_le_of_abs {S : AdditiveASpec} (j : Fin S.slow.count) (E : ℕ)
    (hE : -(S.slow.exponent j) ≤ (E : ℚ)) :
    outerNegativePower S j ≤ additiveASlowDenominator S * E := by
  obtain ⟨k, hk⟩ := additiveASlowDenominator_dvd S j
  have hmul : S.slow.exponent j * ((S.slow.exponent j).den : ℚ) = ((S.slow.exponent j).num : ℚ) :=
    Rat.mul_den_eq_num _
  have hq : -(S.slow.exponent j) * (additiveASlowDenominator S : ℚ) =
      (((-(S.slow.exponent j).num) * (k : ℤ) : ℤ) : ℚ) := by
    rw [hk]
    push_cast
    linear_combination (-(k : ℚ)) * hmul
  have hd : (0 : ℚ) ≤ (additiveASlowDenominator S : ℚ) := Nat.cast_nonneg _
  have hle : (((-(S.slow.exponent j).num) * (k : ℤ) : ℤ) : ℚ) ≤
      (((additiveASlowDenominator S * E : ℕ) : ℤ) : ℚ) := by
    rw [← hq]
    push_cast
    have := mul_le_mul_of_nonneg_right hE hd
    linarith
  unfold outerNegativePower
  rw [hq, Rat.num_intCast]
  exact Int.toNat_le.mpr (by exact_mod_cast hle)

/-- If the unit `U` lies within `18 κ` of `1` and the second parameter `κ E` is small, then the real
powers `‖U‖ ^ t` with `|t| ≤ E` are bounded by `2` for `t < 0` and by `2 ^ E` for `t ≥ 0`. -/
private lemma outerSlow_norm_rpow_le {U : ℂ} {κ t : ℝ} {E : ℕ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 1000)
    (hκE : κ * E ≤ 1 / 1000) (hU : ‖U - 1‖ ≤ 18 * κ) (ht : |t| ≤ E) :
    (t < 0 → ‖U‖ ^ t ≤ 2) ∧ (0 ≤ t → ‖U‖ ^ t ≤ 2 ^ E) := by
  have hn := abs_norm_sub_norm_le U 1
  rw [norm_one] at hn
  have hab := abs_le.mp (hn.trans hU)
  have hlow : 1 - 18 * κ ≤ ‖U‖ := by linarith [hab.1]
  have hup : ‖U‖ ≤ 1 + 18 * κ := by linarith [hab.2]
  have hx0 : 0 < 1 - 18 * κ := by linarith
  have hx1 : 1 - 18 * κ ≤ 1 := by linarith
  have hEκ : 18 * κ * E ≤ 18 / 1000 := by nlinarith [hκE]
  have hta := abs_le.mp ht
  constructor
  · intro ht0
    have h1 : ‖U‖ ^ t ≤ (1 - 18 * κ) ^ t := Real.rpow_le_rpow_of_nonpos hx0 hlow ht0.le
    have h2 : (1 - 18 * κ) ^ t ≤ (1 - 18 * κ) ^ (-(E : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith [hta.1])
    have h3 : (1 - 18 * κ) ^ (-(E : ℝ)) = ((1 - 18 * κ) ^ E)⁻¹ := by
      rw [Real.rpow_neg hx0.le, Real.rpow_natCast]
    have hB : 1 + (E : ℝ) * (-(18 * κ)) ≤ (1 + -(18 * κ)) ^ E :=
      one_add_mul_le_pow (by linarith) E
    have hB' : (1 + -(18 * κ)) = 1 - 18 * κ := by ring
    rw [hB'] at hB
    have h4 : (1 / 2 : ℝ) ≤ (1 - 18 * κ) ^ E := by nlinarith
    have h5 := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h4
    have h6 : ((1 : ℝ) / 2)⁻¹ = 2 := by norm_num
    linarith
  · intro ht0
    have h1 : ‖U‖ ^ t ≤ 2 ^ t := Real.rpow_le_rpow (norm_nonneg _) (by linarith) ht0
    have h2 : (2 : ℝ) ^ t ≤ (2 : ℝ) ^ (E : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hta.2
    rw [Real.rpow_natCast] at h2
    linarith

/-- The unit `inverseAction (1, a, 1 - b)` is within `18 κ` of `1` when `‖a‖, ‖b‖ ≤ κ ≤ 1/1000`. -/
private lemma outerSlow_unit_sub_one {a b : ℂ} {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 1000)
    (ha : ‖a‖ ≤ κ) (hb : ‖b‖ ≤ κ) :
    ‖inverseAction (1, a, 1 - b) - 1‖ ≤ 18 * κ := by
  have hmem : ((1 : ℂ), a, 1 - b) ∈ inverseActionRoom := by
    refine ⟨?_, ?_, ?_⟩
    · show ‖a‖ < 1 / 64
      linarith
    · show ‖(1 : ℂ)‖ / 2 < ‖1 - b‖
      have h1 : ‖(1 : ℂ)‖ - ‖b‖ ≤ ‖(1 : ℂ) - b‖ := norm_sub_norm_le _ _
      rw [norm_one] at h1 ⊢
      linarith
    · show -(‖(1 : ℂ) - b‖ * ‖(1 : ℂ)‖ / 2) < ((1 - b) * starRingEnd ℂ 1).re
      have hbre : b.re ≤ ‖b‖ := Complex.re_le_norm b
      have h2 : ((1 : ℂ) - b).re = 1 - b.re := by simp
      rw [map_one, mul_one, h2, norm_one]
      have := norm_nonneg ((1 : ℂ) - b)
      linarith
  obtain ⟨-, hs, -⟩ := inverseAction_spec.2 _ hmem
  dsimp only at hs
  have hab : ‖(1 : ℂ) - b‖ ≤ 1 + κ := by
    have := norm_sub_le (1 : ℂ) b
    rw [norm_one] at this
    linarith
  have hprod : ‖a‖ * ‖(1 : ℂ) - b‖ ≤ κ * (1 + κ) := mul_le_mul ha hab (norm_nonneg _) hκ0
  have hsplit : inverseAction (1, a, 1 - b) - 1 =
      (inverseAction (1, a, 1 - b) - (1 - b)) + (-b) := by ring
  rw [hsplit]
  calc ‖(inverseAction (1, a, 1 - b) - (1 - b)) + -b‖
      ≤ ‖inverseAction (1, a, 1 - b) - (1 - b)‖ + ‖-b‖ := norm_add_le _ _
    _ ≤ 16 * ‖a‖ * ‖(1 : ℂ) - b‖ + κ := by rw [norm_neg]; linarith
    _ ≤ 18 * κ := by nlinarith [mul_nonneg hκ0 (by linarith : (0 : ℝ) ≤ 1 - 16 * κ)]

/-- Core of the slope-room bound with the room constants as real parameters. -/
private lemma outerSlow_core {S : AdditiveASpec} {c m ρ R : ℝ} {E : ℕ}
    (hc : 0 < c) (hmρ : m ≤ ρ) (hm8 : m ≤ 1 / 8)
    (hΛ : c * (8 * additiveAChargeRadius (additiveASlowDenominator S)) ^
      (additiveASlowDenominator S * (1 + E)) ≤ 1 / 2000)
    (hE : ∀ j : Fin S.slow.count, |((S.slow.exponent j : ℚ) : ℝ)| ≤ (E : ℝ))
    {ζ : Fin 5 → ℂ} (hζ : ‖ζ‖ < 8 * additiveAChargeRadius (additiveASlowDenominator S))
    {y : AdditiveABoundedPoint S} (hy1 : ‖y.1‖ < 7 / 4 * (c * m))
    (hy2 : ‖y.2.1‖ < 7 / 4 * (c * m))
    (hy3 : ‖y.2.2.2 - complexify S.parameterCenter‖ < 7 / 4 * (c * R)) :
    outerArguments S ζ y ∈ formalSlowRoom S (ρ / 2) (R / 2) := by
  set d := additiveASlowDenominator S with hd_def
  have hd1 : 1 ≤ d := additiveASlowDenominator_pos S
  have hd1' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  set R8 := 8 * additiveAChargeRadius d with hR8_def
  have hR8 : (256 : ℝ) ≤ R8 := by
    rw [hR8_def]; unfold additiveAChargeRadius; linarith
  have hR8one : (1 : ℝ) ≤ R8 := by linarith
  have hR82 : (2 : ℝ) ≤ R8 := by linarith
  set P := R8 ^ d with hP_def
  set M := R8 ^ (d * E) with hM_def
  have hP1 : 1 ≤ P := one_le_pow₀ hR8one
  have hM1 : 1 ≤ M := one_le_pow₀ hR8one
  have hP0 : 0 ≤ P := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hP_pos : 0 < P := by linarith
  have hM_pos : 0 < M := by linarith
  have h2EM : (2 : ℝ) ^ E ≤ M :=
    le_trans (pow_le_pow_left₀ (by norm_num) hR82 E)
      (pow_le_pow_right₀ hR8one (Nat.le_mul_of_pos_left E hd1))
  have hE2 : (E : ℝ) ≤ (2 : ℝ) ^ E := by exact_mod_cast (Nat.lt_two_pow_self (n := E)).le
  have hEM : (E : ℝ) ≤ M := le_trans hE2 h2EM
  have hΛ' : c * (P * M) ≤ 1 / 2000 := by
    have hpow : R8 ^ (d * (1 + E)) = P * M := by
      rw [hP_def, hM_def, ← pow_add]; congr 1; ring
    rw [← hpow]; exact hΛ
  have hPM1 : 1 ≤ P * M := one_le_mul_of_one_le_of_one_le hP1 hM1
  have hc_le : c ≤ 1 / 2000 := le_trans (le_mul_of_one_le_right hc.le hPM1) hΛ'
  have hcM : c * M ≤ 1 / 2000 :=
    le_trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hM0 hP1) hc.le) hΛ'
  have hcP : c * P ≤ 1 / 2000 :=
    le_trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hP0 hM1) hc.le) hΛ'
  have hcm : 0 < c * m := by have := norm_nonneg y.1; linarith
  have hm_pos : 0 < m := pos_of_mul_pos_right hcm hc.le
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hm_pos hmρ
  have hcR : 0 < c * R := by
    have := norm_nonneg (y.2.2.2 - complexify S.parameterCenter); linarith
  have hR_pos : 0 < R := pos_of_mul_pos_right hcR hc.le
  set κ := ‖y.1‖ * P with hκ_def
  have hκ0 : 0 ≤ κ := mul_nonneg (norm_nonneg _) hP0
  have hκM : κ * M ≤ 1 / 1000 := by
    have h1 : ‖y.1‖ * (P * M) ≤ 7 / 4 * (c * m) * (P * M) :=
      mul_le_mul_of_nonneg_right hy1.le (mul_nonneg hP0 hM0)
    have h2 : κ * M = ‖y.1‖ * (P * M) := by rw [hκ_def]; ring
    have h3 : 7 / 4 * (c * m) * (P * M) = 7 / 4 * m * (c * (P * M)) := by ring
    have h4 : 7 / 4 * m * (c * (P * M)) ≤ 7 / 4 * m * (1 / 2000) :=
      mul_le_mul_of_nonneg_left hΛ' (by linarith)
    linarith
  have hκ : κ ≤ 1 / 1000 := le_trans (le_mul_of_one_le_right hκ0 hM1) hκM
  have hκE : κ * E ≤ 1 / 1000 := le_trans (mul_le_mul_of_nonneg_left hEM hκ0) hκM
  have hζ0 : ‖ζ 0‖ ≤ R8 := le_trans (norm_le_pi_norm ζ 0) hζ.le
  have hζ1 : ‖ζ 1‖ ≤ R8 := le_trans (norm_le_pi_norm ζ 1) hζ.le
  have ha : ‖y.1 * ζ 0 ^ d‖ ≤ κ := by
    rw [norm_mul, norm_pow, hκ_def]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hζ0 d) (norm_nonneg _)
  have hb : ‖y.1 * ζ 0 ^ (d - 1) * ζ 1‖ ≤ κ := by
    have hpow : R8 ^ (d - 1) * R8 = P := by
      rw [hP_def, ← pow_succ]; congr 1; omega
    have hA : ‖ζ 0‖ ^ (d - 1) ≤ R8 ^ (d - 1) := pow_le_pow_left₀ (norm_nonneg _) hζ0 _
    have hB : ‖y.1‖ * ‖ζ 0‖ ^ (d - 1) * ‖ζ 1‖ ≤ ‖y.1‖ * R8 ^ (d - 1) * R8 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hA (norm_nonneg _)) hζ1 (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (pow_nonneg (by linarith) _))
    rw [norm_mul, norm_mul, norm_pow, hκ_def, ← hpow]
    calc _ ≤ ‖y.1‖ * R8 ^ (d - 1) * R8 := hB
      _ = ‖y.1‖ * (R8 ^ (d - 1) * R8) := by ring
  have hU : ‖outerUnit S ζ y - 1‖ ≤ 18 * κ :=
    outerSlow_unit_sub_one (a := y.1 * ζ 0 ^ d) (b := y.1 * ζ 0 ^ (d - 1) * ζ 1) hκ0 hκ ha hb
  have hUlo : 1 - 18 * κ ≤ ‖outerUnit S ζ y‖ := by
    have hn := abs_norm_sub_norm_le (outerUnit S ζ y) 1
    rw [norm_one] at hn
    linarith [(abs_le.mp (hn.trans hU)).1]
  have hUpos : 1 / 2 ≤ ‖outerUnit S ζ y‖ := by linarith
  have hslot : ∀ j : Fin S.slow.count,
      ‖y.2.1 j * outerUnit S ζ y ^ ((S.slow.exponent j : ℚ) : ℂ) *
        (if S.slow.exponent j < 0 then ζ 0 ^ outerNegativePower S j else 1)‖ < 4 * (ρ / 2) := by
    intro j
    have hyj : ‖y.2.1 j‖ < 7 / 4 * (c * m) := lt_of_le_of_lt (norm_le_pi_norm y.2.1 j) hy2
    obtain ⟨hneg, hpos⟩ := outerSlow_norm_rpow_le hκ0 hκ hκE hU (hE j)
    have hEj : -(S.slow.exponent j) ≤ (E : ℚ) := by
      have h0 := (abs_le.mp (hE j)).1
      have h' : ((-(S.slow.exponent j) : ℚ) : ℝ) ≤ ((E : ℚ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast h'
    have hNj : outerNegativePower S j ≤ d * E := outerNegativePower_le_of_abs j E hEj
    have hN : ‖ζ 0 ^ outerNegativePower S j‖ ≤ M := by
      rw [norm_pow]
      exact le_trans (pow_le_pow_left₀ (norm_nonneg _) hζ0 _) (pow_le_pow_right₀ hR8one hNj)
    have hexp : ((S.slow.exponent j : ℚ) : ℂ) = (((S.slow.exponent j : ℚ) : ℝ) : ℂ) :=
      (Complex.ofReal_ratCast _).symm
    rw [hexp, norm_mul, norm_mul, Complex.norm_cpow_real]
    split_ifs with hlt
    · have hlt' : ((S.slow.exponent j : ℚ) : ℝ) < 0 := by exact_mod_cast hlt
      have h2 := hneg hlt'
      have h3 : ‖y.2.1 j‖ * ‖outerUnit S ζ y‖ ^ ((S.slow.exponent j : ℚ) : ℝ) *
          ‖ζ 0 ^ outerNegativePower S j‖ ≤ ‖y.2.1 j‖ * 2 * M :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) hN (norm_nonneg _)
          (by positivity)
      have h4 : ‖y.2.1 j‖ * 2 * M < 7 / 4 * (c * m) * 2 * M :=
        mul_lt_mul_of_pos_right (by linarith) hM_pos
      have h5 : 7 / 4 * (c * m) * 2 * M = 7 / 2 * (m * (c * M)) := by ring
      have h6 : m * (c * M) ≤ m * (1 / 2000) := mul_le_mul_of_nonneg_left hcM hm_pos.le
      linarith
    · have hnn : 0 ≤ ((S.slow.exponent j : ℚ) : ℝ) := by
        have := not_lt.mp hlt
        exact_mod_cast this
      have h2 := hpos hnn
      have h3 : ‖y.2.1 j‖ * ‖outerUnit S ζ y‖ ^ ((S.slow.exponent j : ℚ) : ℝ) ≤ ‖y.2.1 j‖ * M :=
        mul_le_mul_of_nonneg_left (le_trans h2 h2EM) (norm_nonneg _)
      have h4 : ‖y.2.1 j‖ * M < 7 / 4 * (c * m) * M := mul_lt_mul_of_pos_right hyj hM_pos
      have h5 : 7 / 4 * (c * m) * M = 7 / 4 * (m * (c * M)) := by ring
      have h6 : m * (c * M) ≤ m * (1 / 2000) := mul_le_mul_of_nonneg_left hcM hm_pos.le
      rw [norm_one, mul_one]
      linarith
  have hcorr : ‖y.1 * ζ 0 ^ d / outerUnit S ζ y‖ < 4 * (ρ / 2) := by
    rw [norm_div, norm_mul, norm_pow]
    have h1 : ‖y.1‖ * ‖ζ 0‖ ^ d ≤ κ := by
      rw [hκ_def]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hζ0 d) (norm_nonneg _)
    have h2 : ‖y.1‖ * ‖ζ 0‖ ^ d / ‖outerUnit S ζ y‖ ≤ 2 * κ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg hκ0 (by linarith : (0 : ℝ) ≤ 2 * ‖outerUnit S ζ y‖ - 1)]
    have hκρ : κ < ρ := by
      have h3 : κ < 7 / 4 * (c * m) * P := by
        rw [hκ_def]; exact mul_lt_mul_of_pos_right hy1 hP_pos
      have h4 : 7 / 4 * (c * m) * P = 7 / 4 * (m * (c * P)) := by ring
      have h5 : m * (c * P) ≤ m * (1 / 2000) := mul_le_mul_of_nonneg_left hcP hm_pos.le
      linarith
    linarith
  have hpar : ‖(fun i : Fin S.ordinaryDimension => outerArguments S ζ y (Fin.natAdd (S.slow.count + 1) i)) -
      complexify S.parameterCenter‖ < 4 * (R / 2) := by
    have hfun : (fun i : Fin S.ordinaryDimension =>
        outerArguments S ζ y (Fin.natAdd (S.slow.count + 1) i)) = y.2.2.2 := by
      funext i
      simp only [outerArguments, Fin.append_right]
    rw [hfun]
    have h1 : c * R ≤ 1 / 2000 * R := mul_le_mul_of_nonneg_right hc_le hR_pos.le
    linarith
  simp only [formalSlowRoom, Set.mem_ofPred_eq]
  refine ⟨?_, hpar⟩
  rw [pi_norm_lt_iff (show (0 : ℝ) < 4 * (ρ / 2) by linarith)]
  intro i
  induction i using Fin.addCases with
  | left j =>
    simp only [outerArguments, Fin.append_left]
    exact hslot j
  | right k =>
    simp only [outerArguments, Fin.append_left, Fin.append_right]
    exact hcorr

/-- On the polydisc of radius `8 r` and the bounded room, the outer formal arguments have profiles below
`2 P.profileRadius` and parameters within `2 P.parameterRadius` of the parameter center (inside the rooms of every
formal primitive of `P`, `P.formal_profile`, `P.formal_parameter`).
Proof sketch: as in `outerArguments_analytic` (OuterAnalytic.lean): `‖U' - 1‖ < 1/8`; each profile slot is bounded by
`‖χ‖ (9/8)^E (8 r)^{d |e|}` (positive and negative profiles) or `‖δ‖ (8 r)^d (8/7)` (correction), with
`‖χ‖, ‖δ‖ < 7/4 c' m`, `m ≤ P.profileRadius`, `c' ≤ (1/2000) / (8 r)^{d (1 + E)}` (`additiveAChargeCoreFraction`,
`additiveARoomDenominator = additiveASlowDenominator`, `|e_j| ≤ E`, `d |e_j| ≤ d E` for negative `e_j`), so below
`P.profileRadius`; the parameters `y.2.2.2` are within `7/4 c' P.parameterRadius`. Source: `06-additive.tex:1079–1089`. -/
theorem outerArguments_slopeRoom {S : AdditiveASpec}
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
    ∀ ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (8 * r), ∀ w ∈ room,
      outerArguments S ζ (additiveAComplexBoundedCLM C w) ∈
        formalSlowRoom S (P.profileRadius / 2) (P.parameterRadius / 2) := by
  intro d r room ζ hζ w hw
  obtain ⟨hbox, -⟩ := hw
  obtain ⟨h1, h2, -, h4⟩ := hbox
  have hΛ : c' * (8 * additiveAChargeRadius (additiveASlowDenominator S)) ^
      (additiveASlowDenominator S * (1 + additiveARoomExponentBound (additiveARoomData S))) ≤
        1 / 2000 := by
    have h := hcc
    unfold additiveAChargeCoreFraction at h
    have hpos : 0 < (8 * additiveAChargeRadius (additiveASlowDenominator S)) ^
        (additiveASlowDenominator S * (1 + additiveARoomExponentBound (additiveARoomData S))) := by
      apply pow_pos
      have := additiveAChargeRadius_pos (additiveASlowDenominator S)
      linarith
    have h' := (le_div_iff₀ hpos).mp h
    have hfrac : additiveAChargeFraction (additiveARoomData S) ≤ 1 / 2000 := by
      unfold additiveAChargeFraction passageFraction
      exact min_le_left _ _
    linarith
  have hE : ∀ j : Fin S.slow.count, |((S.slow.exponent j : ℚ) : ℝ)| ≤
      ((additiveARoomExponentBound (additiveARoomData S) : ℕ) : ℝ) := by
    intro j
    have hj : ⌈|((S.slow.exponent j : ℚ) : ℝ)|⌉₊ ≤ additiveARoomExponentBound (additiveARoomData S) :=
      Finset.single_le_sum (f := fun k : Fin S.slow.count => ⌈|((S.slow.exponent k : ℚ) : ℝ)|⌉₊)
        (fun k _ => Nat.zero_le _) (Finset.mem_univ j)
    exact (Nat.le_ceil _).trans (by exact_mod_cast hj)
  have hm8 : min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt ≤ 1 / 8 :=
    le_trans (min_le_right _ _) L.geometry.tilt_small.le
  have hmρ : min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt ≤ P.profileRadius :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have hζ' : ‖ζ‖ < 8 * additiveAChargeRadius (additiveASlowDenominator S) :=
    mem_ball_zero_iff.mp hζ
  exact outerSlow_core hc' hmρ hm8 hΛ hE hζ' h1 h2 h4

end Hilbert16.AdditiveA
