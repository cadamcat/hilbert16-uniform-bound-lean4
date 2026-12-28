import Hilbert16.AdditiveA.ChargeBaseDefs
import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageExistence
import Hilbert16.AdditiveA.PassageRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.FormalRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrAnchor
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrBound
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrComparison
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrCongr
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrTail
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrTrunc
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerAnchorLateral
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerFormalArgs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerPointMem
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.ResonantVanish
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.SlopeTruncationDeriv
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Split
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.Series
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # Bounds, anchor stability and inner expansion of the slow increment -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- A power of `1/2` as an exponential. -/
private lemma half_pow_eq_exp (n : ℕ) :
    (1 / 2 : ℝ) ^ n = Real.exp (-((n : ℝ) * Real.log 2)) := by
  have h : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [h, ← Real.exp_nat_mul]
  congr 1
  ring

/-- Linear weights against `(1/2)^m` are dominated by a Gaussian-free exponential tail. -/
private lemma nat_add_one_mul_half_pow_le (m : ℕ) :
    ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m ≤
      (2 / Real.log 2) * Real.exp (-(Real.log 2 / 2) * m) := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL0 : Real.log 2 ≠ 0 := hL.ne'
  have hL1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h1 := Real.add_one_le_exp ((Real.log 2 / 2) * m)
  have h2 : (m : ℝ) + 1 ≤ (2 / Real.log 2) * Real.exp ((Real.log 2 / 2) * m) := by
    have h3 : (2 / Real.log 2) * ((Real.log 2 / 2) * m + 1) = m + 2 / Real.log 2 := by
      field_simp
    have h4 : (2 / Real.log 2) * ((Real.log 2 / 2) * m + 1) ≤
        (2 / Real.log 2) * Real.exp ((Real.log 2 / 2) * m) :=
      mul_le_mul_of_nonneg_left h1 (div_pos two_pos hL).le
    have h5 : (1 : ℝ) ≤ 2 / Real.log 2 := by
      rw [le_div_iff₀ hL]
      linarith
    linarith
  rw [half_pow_eq_exp]
  calc ((m : ℝ) + 1) * Real.exp (-((m : ℝ) * Real.log 2))
      ≤ ((2 / Real.log 2) * Real.exp ((Real.log 2 / 2) * m)) * Real.exp (-((m : ℝ) * Real.log 2)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (2 / Real.log 2) * Real.exp (-(Real.log 2 / 2) * m) := by
        have e : (Real.log 2 / 2) * m + -((m : ℝ) * Real.log 2) = -(Real.log 2 / 2) * m := by ring
        rw [mul_assoc, ← Real.exp_add, e]

/-- The positive slow powers are bounded by the common denominator times `1 + E`. -/
private lemma innerPositivePower_le (S : AdditiveASpec) (j : Fin S.slow.count) :
    innerPositivePower S j ≤
      additiveASlowDenominator S * (1 + additiveARoomExponentBound (additiveARoomData S)) := by
  obtain ⟨k, hk⟩ : (S.slow.exponent j).den ∣ additiveASlowDenominator S :=
    Finset.dvd_prod_of_mem (fun i => (S.slow.exponent i).den) (Finset.mem_univ j)
  have hint : S.slow.exponent j * (additiveASlowDenominator S : ℚ) =
      (((S.slow.exponent j).num * k : ℤ) : ℚ) := by
    rw [hk]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  have hE : ⌈|((S.slow.exponent j : ℚ) : ℝ)|⌉₊ ≤ additiveARoomExponentBound (additiveARoomData S) :=
    Finset.single_le_sum (f := fun i : Fin S.slow.count => ⌈|((S.slow.exponent i : ℚ) : ℝ)|⌉₊)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
  have hle : ((S.slow.exponent j : ℚ) : ℝ) ≤ (additiveARoomExponentBound (additiveARoomData S) : ℝ) := by
    have h1 := Nat.le_ceil |((S.slow.exponent j : ℚ) : ℝ)|
    have h2 : (⌈|((S.slow.exponent j : ℚ) : ℝ)|⌉₊ : ℝ) ≤
        (additiveARoomExponentBound (additiveARoomData S) : ℝ) := by exact_mod_cast hE
    exact le_trans (le_trans (le_abs_self _) h1) h2
  have hleQ : S.slow.exponent j ≤ (additiveARoomExponentBound (additiveARoomData S) : ℚ) := by
    exact_mod_cast hle
  have hD : (0 : ℚ) ≤ (additiveASlowDenominator S : ℚ) := by positivity
  have hq : (((S.slow.exponent j).num * k : ℤ) : ℚ) ≤
      (((additiveARoomExponentBound (additiveARoomData S) * additiveASlowDenominator S : ℕ) : ℤ) : ℚ) := by
    rw [← hint]
    push_cast
    exact mul_le_mul_of_nonneg_right hleQ hD
  have hz : (S.slow.exponent j).num * k ≤
      ((additiveARoomExponentBound (additiveARoomData S) * additiveASlowDenominator S : ℕ) : ℤ) := by
    exact_mod_cast hq
  have hmul : additiveARoomExponentBound (additiveARoomData S) * additiveASlowDenominator S ≤
      additiveASlowDenominator S * (1 + additiveARoomExponentBound (additiveARoomData S)) := by
    rw [mul_comm (additiveARoomExponentBound (additiveARoomData S))]
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ 1)
  unfold innerPositivePower
  rw [hint, Rat.num_intCast]
  exact le_trans (Int.toNat_le.2 hz) hmul

/-- The common core-fraction bound: `c' (8 r)^{d (1 + E)} ≤ 1/2000` and the base `8 r` is at least one. -/
private lemma core_fraction_le (S : AdditiveASpec) {c' : ℝ}
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) :
    1 ≤ (8 * additiveAChargeRadius (additiveASlowDenominator S)) ^
        (additiveASlowDenominator S * (1 + additiveARoomExponentBound (additiveARoomData S))) ∧
      c' * (8 * additiveAChargeRadius (additiveASlowDenominator S)) ^
        (additiveASlowDenominator S * (1 + additiveARoomExponentBound (additiveARoomData S))) ≤ 1 / 2000 := by
  unfold additiveAChargeCoreFraction at hcc
  change c' ≤ additiveAChargeFraction (additiveARoomData S) /
    (8 * additiveAChargeRadius (additiveASlowDenominator S)) ^
      (additiveASlowDenominator S * (1 + additiveARoomExponentBound (additiveARoomData S))) at hcc
  have hr : 1 ≤ 8 * additiveAChargeRadius (additiveASlowDenominator S) := by
    unfold additiveAChargeRadius
    have : (0 : ℝ) ≤ (additiveASlowDenominator S : ℝ) := Nat.cast_nonneg _
    linarith
  have hX1 : 1 ≤ (8 * additiveAChargeRadius (additiveASlowDenominator S)) ^
      (additiveASlowDenominator S * (1 + additiveARoomExponentBound (additiveARoomData S))) :=
    one_le_pow₀ hr
  have hX0 : 0 < (8 * additiveAChargeRadius (additiveASlowDenominator S)) ^
      (additiveASlowDenominator S * (1 + additiveARoomExponentBound (additiveARoomData S))) :=
    lt_of_lt_of_le one_pos hX1
  have hfr : additiveAChargeFraction (additiveARoomData S) ≤ 1 / 2000 := by
    unfold additiveAChargeFraction passageFraction
    exact min_le_left _ _
  refine ⟨hX1, ?_⟩
  exact le_trans ((le_div_iff₀ hX0).1 hcc) hfr

/-- The inner formal arguments with amplitudes below `ρ0` and `‖z‖ ≤ R0` have profile norm at most `ρ0 R0^N`. -/
private lemma inner_profile_le {S : AdditiveASpec} (y : AdditiveABoundedPoint S) (z : ℂ)
    {ρ0 R0 : ℝ} {N : ℕ} (hρ : 0 ≤ ρ0) (hR : 1 ≤ R0) (hz : ‖z‖ ≤ R0)
    (hy1 : ‖y.1‖ ≤ ρ0) (hy2 : ‖y.2.1‖ ≤ ρ0)
    (hN : ∀ j : Fin S.slow.count, innerPositivePower S j ≤ N) :
    ‖(fun a : Fin (S.slow.count + 1) => innerFormalArguments S z y (Fin.castAdd S.ordinaryDimension a))‖ ≤
      ρ0 * R0 ^ N := by
  have hM : 0 ≤ ρ0 * R0 ^ N := mul_nonneg hρ (pow_nonneg (by linarith) _)
  have hR1 : (1 : ℝ) ≤ R0 ^ N := one_le_pow₀ hR
  rw [pi_norm_le_iff_of_nonneg hM]
  intro a
  simp only [innerFormalArguments, Fin.append_left]
  induction a using Fin.addCases with
  | left j =>
    simp only [Fin.append_left]
    rw [norm_mul]
    have hyj : ‖y.2.1 j‖ ≤ ρ0 := le_trans (norm_le_pi_norm y.2.1 j) hy2
    split_ifs with hneg
    · simpa using le_trans hyj (le_mul_of_one_le_right hρ hR1)
    · rw [norm_pow]
      have hzp : ‖z‖ ^ innerPositivePower S j ≤ R0 ^ N :=
        le_trans (pow_le_pow_left₀ (norm_nonneg _) hz _) (pow_le_pow_right₀ hR (hN j))
      calc ‖y.2.1 j‖ * ‖z‖ ^ innerPositivePower S j ≤ ρ0 * R0 ^ N :=
            mul_le_mul hyj hzp (by positivity) hρ
  | right k =>
    simp only [Fin.append_right]
    have hk : ‖y.1‖ ≤ ρ0 := hy1
    exact le_trans hk (le_mul_of_one_le_right hρ hR1)

/-- The inner formal arguments lie in the profile and parameter domains of the formal primitive `P.formal`
for `‖z‖ < 8 r` and amplitudes in the charge box. -/
private lemma formal_args_domain {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
    {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A) {c' : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S))
    (y : AdditiveABoundedPoint S) (z : ℂ)
    (hz : ‖z‖ < 8 * additiveAChargeRadius (additiveASlowDenominator S))
    (hy : y ∈ additiveABoundedBox S (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius))) :
    ‖(fun a : Fin (S.slow.count + 1) => innerFormalArguments S z y (Fin.castAdd S.ordinaryDimension a))‖ <
        (P.formal 1 (fun _ => .slope) (fun _ => 0)).profileRadius ∧
      ‖(fun a : Fin S.ordinaryDimension => innerFormalArguments S z y (Fin.natAdd (S.slow.count + 1) a)) -
          complexify S.parameterCenter‖ < (P.formal 1 (fun _ => .slope) (fun _ => 0)).parameterRadius := by
  obtain ⟨hy1, hy2, -, hy4⟩ := hy
  obtain ⟨hX1, hc2⟩ := core_fraction_le S hcc
  set X := (8 * additiveAChargeRadius (additiveASlowDenominator S)) ^
    (additiveASlowDenominator S * (1 + additiveARoomExponentBound (additiveARoomData S))) with hXdef
  have hX0 : 0 ≤ X := le_trans zero_le_one hX1
  have hcle : c' ≤ 1 / 2000 := by
    have := le_mul_of_one_le_right hc'.le hX1
    linarith
  have hmin : min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt ≤ P.profileRadius :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have hρ0 : 0 ≤ 7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt) :=
    (norm_nonneg y.1).trans hy1.le
  have hR1 : (1 : ℝ) ≤ 8 * additiveAChargeRadius (additiveASlowDenominator S) := by
    unfold additiveAChargeRadius
    have : (0 : ℝ) ≤ (additiveASlowDenominator S : ℝ) := Nat.cast_nonneg _
    linarith
  have hprof := inner_profile_le y z hρ0 hR1 hz.le hy1.le hy2.le
    (fun j => innerPositivePower_le S j)
  rw [← hXdef] at hprof
  have hA1 : c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt * X ≤
      c' * P.profileRadius * X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin hc'.le) hX0
  have hA3 : c' * X * P.profileRadius ≤ 1 / 2000 * P.profileRadius :=
    mul_le_mul_of_nonneg_right hc2 P.profileRadius_positive.le
  have hρP : 8 * P.profileRadius ≤ (P.formal 1 (fun _ => .slope) (fun _ => 0)).profileRadius :=
    P.formal_profile 1 (fun _ => .slope) (fun _ => 0)
  have hfinal : 7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt) * X <
      8 * P.profileRadius := by
    linarith [P.profileRadius_positive]
  refine ⟨lt_of_le_of_lt hprof (lt_of_lt_of_le hfinal hρP), ?_⟩
  have heq : (fun a : Fin S.ordinaryDimension => innerFormalArguments S z y (Fin.natAdd (S.slow.count + 1) a)) -
      complexify S.parameterCenter = y.2.2.2 - complexify S.parameterCenter := by
    ext a
    simp [innerFormalArguments, Fin.append_right]
  rw [heq]
  have hcε : c' * P.parameterRadius ≤ 1 / 2000 * P.parameterRadius :=
    mul_le_mul_of_nonneg_right hcle P.parameterRadius_positive.le
  have hη : 8 * P.parameterRadius ≤ (P.formal 1 (fun _ => .slope) (fun _ => 0)).parameterRadius :=
    P.formal_parameter 1 (fun _ => .slope) (fun _ => 0)
  exact lt_of_lt_of_le (lt_of_lt_of_le hy4 (by linarith [P.parameterRadius_positive])) hη

/-- For small normalization proportions the normalized slow increment at the inner point is bounded, stable under
neighbouring anchors, and has an optimal inner expansion by the formal slope primitive at `L = 0`.
Proof sketch: `ε₀ := min` of the `ε₀` of `incrEntry_bounded`, `incrEntry_anchor` and `1/(2 G₀)` (`slopeTruncAt_tail`).
Bound: `incrEntry_bounded`. Anchor: `incrEntry_anchor`. Formal: `innerFormal := innerFormalSlope P`, `formalRadius := 8 r`, analytic and
Gevrey (`FormalSlowPrimitives.analytic`, `gevrey` at `innerFormalArguments S z y`, in the room for `‖z‖ < 8 r` by
`innerFormalArguments_room`, `P.formal_profile`); `proportion₀ := min c₀ (1/(4 G₀))`; in the window (non-empty only for `p ‖q‖ ≥ 1`)
`incrEntry_comparison` gives `K₀^{J+1} J! (2/‖q‖)^J ≤ K₀ (2 K₀ p)^J ≤ K₀ 2^{-J}` (`J! ≤ J^J`, `p ≤ 1/(4 K₀)`) and `slopeTruncAt_tail`
the normalization difference `≤ G₀ (J+1) 2^{-J}` (`J ≤ p ‖q‖ ≤ 2 p R ≤ R/(2 G₀)`, `max 1 ⌊ε R⌋ ≤ ε R ≤ R/(2 G₀)`, and `min ≥ min (J, ε R/2)`;
when `ε R/2 < J`, `2^{-ε R/2} ≤ 2^{-ε ‖q‖/4}`); `J ≥ p ‖q‖/2`. Direct argument (`06-additive.tex:813–826,851–948`). Moduli `q₀ = innerModulus`, `R₀ = innerOuterModulus`. Along the radial path from
`R` to `‖q‖` and the bounded-angle arc to `q` (in the right half of the polygon), `d/dζ σ̃ = b/ζ` (`slowPart_hasDerivAt`-type, with
the inner point's clock) and `d/dζ P^J = b^{<J}/ζ` (`slopeTruncation_hasDerivAt`); `‖b - b^{<J}‖ ≤ K^{J+1} J! ‖ζ‖^{-J}`
(`A.formal.lateral_remainder .slope`, working points along the path, `J ≤ c ‖ζ‖`). So `σ̃(q) - σ̃(R) = P^J(q) - P^J(R) + O(K^{J+1} J! ‖q‖^{-J})`
uniformly in `R/‖q‖`. (Bound) take a fixed `J₀ ≥ 1`: `P^{J₀}(q)` at `L = 0` (formal arguments relative to `q`; the lateral primitive at the clock `q/2` has the
same increments, `slowIncrement_congr`): bounded (Gevrey); `N_R - P^{J₀}(R)`: Gevrey tail `∑_{J₀ ≤ j < J_R}` plus the resonant term `B_{0,1}(X(R)) log (R/(q/2))` with
`B_{0,1}` vanishing on the positive slice (`slopeResonant_vanish`) and the negative profiles and correction at `R` of size `(‖q‖/R)^{ρ}`, so
`‖B_{0,1}(X(R))‖ log (R/‖q‖) ≤ C` (Schwarz lemma in the negative slots). (Anchor) neighbouring anchors: the slope entries at outer
moduli `R₀ ≤ R₀' ≤ 2 R₀` differ by `e^{-c R}` along the path (`lateral_inner_anchor`-type bound for the graph, through the state slope),
the two normalizations by Gevrey tails, the extra path piece `[R, R']` by the formal comparison. (Formal) `innerFormal k z w :=
(B_k(innerFormalArguments S z y)).coeff 0` — the formal slope primitive at `w = q`, `L = log (w/q) = 0`, relative to the clock `q` — with `J ≤ p ‖q‖` in the comparison and
`N_R - P^J(R)` exponentially small when `J ≤ ε R`… use `P^J(R) - P^{J_R}(R)` small for both `J, J_R` in the optimal range at `R`.
Source: `06-additive.tex:729–1001`. -/
theorem incrEntry_estimates {S : AdditiveASpec}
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
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    (∃ G : ℝ, 1 ≤ G ∧ ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a), InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
      ‖incrEntry P upper ε R q z (additiveAComplexBoundedCLM C w)‖ ≤ G) ∧
    (∃ c A P' : ℝ, 0 < c ∧ 0 < A ∧ 0 < P' ∧
      ∀ (R R' : ℝ) (q z : ℂ) (w : ComplexSpace a), 1 ≤ R → R ≤ R' → R' ≤ 2 * R →
        q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖z‖ < 2 * r → w ∈ room →
        ‖z‖ ^ d * R' < 128 * ‖q‖ →
          ‖incrEntry P upper ε R q z (additiveAComplexBoundedCLM C w) - incrEntry P upper ε R' q z (additiveAComplexBoundedCLM C w)‖ ≤ A * (1 + R) ^ P' * Real.exp (-c * R)) ∧
    ∃ (innerFormal : ℕ → ℂ → ComplexSpace a → ℂ) (formalRadius g : ℝ), 4 * r < formalRadius ∧ 1 ≤ g ∧
      (∀ k, AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a => innerFormal k p.1 p.2)
        (Metric.ball 0 formalRadius ×ˢ room)) ∧
      (∀ (k : ℕ) (z : ℂ) (w : ComplexSpace a), ‖z‖ < formalRadius → w ∈ room →
        ‖innerFormal k z w‖ ≤ g ^ (k + 1) * (k.factorial : ℝ)) ∧
      ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
        ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
        ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
        ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a), InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
        ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
          ‖incrEntry P upper ε R q z (additiveAComplexBoundedCLM C w) - ∑ k ∈ Finset.range J, innerFormal k z w * q⁻¹ ^ k‖ ≤
            constant * Real.exp (-(decay * ‖q‖)) := by
  intro d r room
  obtain ⟨ε₁, hε₁, hB⟩ := incrEntry_bounded P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper
  obtain ⟨ε₂, hε₂, hA⟩ := incrEntry_anchor P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper
  obtain ⟨G₀, hG₀, hT⟩ := slopeTruncAt_tail P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper
  obtain ⟨K₀, c₀, hK₀, hc₀, hCmp⟩ := incrEntry_comparison P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper
  obtain ⟨hAnArgs, -⟩ := innerFormalArguments_room P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper
  have hG₀pos : 0 < G₀ := by linarith
  have hθ3 : (3 : ℝ) ≤ θ₀ := by
    have := le_max_left (1 : ℝ) L.geometry.threshold
    linarith
  have hr : 0 < r := by
    simp only [r, additiveAChargeRadius]
    positivity
  have hε₃ : 0 < 1 / (2 * G₀) := div_pos one_pos (by linarith)
  refine ⟨min ε₁ (min ε₂ (1 / (2 * G₀))), lt_min hε₁ (lt_min hε₂ hε₃), fun ε hε hεle => ?_⟩
  have hεa : ε ≤ ε₁ := le_trans hεle (min_le_left _ _)
  have hεb : ε ≤ ε₂ := le_trans hεle (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεc : ε ≤ 1 / (2 * G₀) := le_trans hεle (le_trans (min_le_right _ _) (min_le_right _ _))
  have hεG : ε * (2 * G₀) ≤ 1 := (le_div_iff₀ (by linarith)).1 hεc
  refine ⟨hB ε hε hεa, hA ε hε hεb, ?_⟩
  refine ⟨fun k z w => innerFormalSlope P k z (additiveAComplexBoundedCLM C w), 8 * r,
    max 1 (P.formal 1 (fun _ => .slope) (fun _ => 0)).constant, by linarith, le_max_left _ _,
    ?_, ?_, ?_⟩
  · intro k
    have hF := (P.formal 1 (fun _ => .slope) (fun _ => 0)).analytic 0 1 k 0 (by norm_num) le_rfl
    refine hF.comp hAnArgs ?_
    intro p hp
    have hz : ‖p.1‖ < 8 * r := by
      have h := hp.1
      rw [Metric.mem_ball, dist_zero_right] at h
      exact h
    exact formal_args_domain P hc' hcc (additiveAComplexBoundedCLM C p.2) p.1 hz hp.2.1
  · intro k z w hz hw
    have hD := formal_args_domain P hc' hcc (additiveAComplexBoundedCLM C w) z hz hw.1
    have hG := (P.formal 1 (fun _ => .slope) (fun _ => 0)).gevrey 0 1 k _ (by norm_num) le_rfl hD.1 hD.2
    dsimp only
    unfold innerFormalSlope
    refine le_trans ?_ (le_trans hG ?_)
    · exact Finset.single_le_sum
        (f := fun l => ‖((P.formal 1 (fun _ => .slope) (fun _ => 0)).polynomial 0 1 k
          (innerFormalArguments S z (additiveAComplexBoundedCLM C w))).coeff l‖)
        (fun l _ => norm_nonneg _) (by simp)
    · exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (P.formal 1 (fun _ => .slope) (fun _ => 0)).constant_positive.le
          (le_max_right _ _) _) (Nat.cast_nonneg _)
  refine ⟨min c₀ (min (1 / (4 * G₀)) (1 / (4 * K₀))),
    lt_min hc₀ (lt_min (div_pos one_pos (by linarith)) (div_pos one_pos (by linarith))),
    fun p hp hple => ?_⟩
  have hpc : p ≤ c₀ := le_trans hple (min_le_left _ _)
  have hp4G : p ≤ 1 / (4 * G₀) := le_trans hple (le_trans (min_le_right _ _) (min_le_left _ _))
  have hp4K : p ≤ 1 / (4 * K₀) := le_trans hple (le_trans (min_le_right _ _) (min_le_right _ _))
  have hp4G' : p * (4 * G₀) ≤ 1 := (le_div_iff₀ (by linarith)).1 hp4G
  have hp4K' : p * (4 * K₀) ≤ 1 := (le_div_iff₀ (by linarith)).1 hp4K
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set dec := min (Real.log 2 * p / 2) (Real.log 2 / 2 * min (ε / 4) (p / 2)) with hdec
  have hdec_pos : 0 < dec :=
    lt_min (div_pos (mul_pos hL hp) two_pos)
      (mul_pos (div_pos hL two_pos) (lt_min (div_pos hε (by norm_num)) (div_pos hp two_pos)))
  have hdec1 : dec ≤ Real.log 2 * p / 2 := min_le_left _ _
  have hdec2 : dec ≤ Real.log 2 / 2 * min (ε / 4) (p / 2) := min_le_right _ _
  refine ⟨dec, K₀ + G₀ * (2 / Real.log 2), hdec_pos,
    add_pos hK₀ (mul_pos hG₀pos (div_pos two_pos hL)), ?_⟩
  intro R q z w hIV hw J hJlo hJhi
  dsimp only
  have hq2R : ‖q‖ < 2 * R := hIV.2.1
  have hqre : θ₀ < q.re := hIV.1.1
  have hqpos : 0 < ‖q‖ := lt_of_lt_of_le (by linarith : (0 : ℝ) < q.re) (Complex.re_le_norm q)
  have hpq : 0 < p * ‖q‖ := mul_pos hp hqpos
  have hJ1 : 1 ≤ J := by
    by_contra hcon
    have hJ0 : (J : ℝ) = 0 := by
      have : J = 0 := by omega
      simp [this]
    linarith
  have hJ1r : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have hJge : p * ‖q‖ / 2 ≤ J := by linarith
  have h1pq : 1 ≤ p * ‖q‖ := le_trans hJ1r hJhi
  have h4q : 4 * G₀ ≤ ‖q‖ := by
    have h2 : p * ‖q‖ ≤ 1 / (4 * G₀) * ‖q‖ := mul_le_mul_of_nonneg_right hp4G hqpos.le
    have h3 : 1 ≤ 1 / (4 * G₀) * ‖q‖ := le_trans h1pq h2
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith)] at h3
    linarith
  have hRpos : 0 < R := by linarith
  have hR2 : 1 ≤ R / (2 * G₀) := (le_div_iff₀ (by linarith)).2 (by linarith)
  have hJ2 : (J : ℝ) ≤ R / (2 * G₀) := by
    have h5 : p * ‖q‖ ≤ p * (2 * R) := mul_le_mul_of_nonneg_left hq2R.le hp.le
    have h6 : p * (2 * R) ≤ R / (2 * G₀) := by
      rw [le_div_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_left hp4G' hRpos.le]
    linarith [hJhi]
  have hJc : (J : ℝ) ≤ c₀ * ‖q‖ := le_trans hJhi (mul_le_mul_of_nonneg_right hpc hqpos.le)
  have hεR : ε * R ≤ R / (2 * G₀) := by
    rw [le_div_iff₀ (by linarith)]
    linarith [mul_le_mul_of_nonneg_right hεG hRpos.le]
  have hJ1R : ((max 1 ⌊ε * R⌋₊ : ℕ) : ℝ) ≤ R / (2 * G₀) := by
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le hR2 (le_trans (Nat.floor_le (mul_nonneg hε.le hRpos.le)) hεR)
  have hcmp := hCmp ε R q z w J hIV hw hJ1 hJc
  rw [slowChargeNormalization_eq] at hcmp
  have htail := hT R q z w (max 1 ⌊ε * R⌋₊) J hIV hw (le_max_left _ _) hJ1 hJ1R hJ2
  set x := innerUnitAmplitudes S q z (additiveAComplexBoundedCLM C w) with hx
  set Ssum := ∑ k ∈ Finset.range J, innerFormalSlope P k z (additiveAComplexBoundedCLM C w) * q⁻¹ ^ k
    with hSsum
  set incr := incrEntry P upper ε R q z (additiveAComplexBoundedCLM C w) with hincr
  set m := min (max 1 ⌊ε * R⌋₊) J with hm
  set T1 := slopeTruncAt P (max 1 ⌊ε * R⌋₊) R q x with hT1
  set T2 := slopeTruncAt P J R q x with hT2
  have hmge : min (ε / 4) (p / 2) * ‖q‖ ≤ (m : ℝ) := by
    rw [hm, Nat.cast_min]
    apply le_min
    · have h7 := mul_le_mul_of_nonneg_right (min_le_left (ε / 4) (p / 2)) hqpos.le
      have h8 : ε * ‖q‖ / 4 ≤ ε * R / 2 := by
        linarith [mul_le_mul_of_nonneg_left hq2R.le hε.le]
      have h9 : ε * R / 2 ≤ ((max 1 ⌊ε * R⌋₊ : ℕ) : ℝ) := by
        rw [Nat.cast_max, Nat.cast_one]
        rcases le_total (ε * R) 2 with h | h
        · exact le_max_of_le_left (by linarith)
        · exact le_max_of_le_right (by linarith [Nat.lt_floor_add_one (ε * R)])
      linarith
    · have h7 := mul_le_mul_of_nonneg_right (min_le_right (ε / 4) (p / 2)) hqpos.le
      linarith
  have hsplit : incr - Ssum = (incr - (Ssum + (T1 - T2))) + (T1 - T2) := by ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add hcmp htail).trans ?_
  have hB1 : K₀ ^ (J + 1) * (J.factorial : ℝ) * (2 / ‖q‖) ^ J ≤ K₀ * (1 / 2) ^ J := by
    have hfac : (J.factorial : ℝ) ≤ (J : ℝ) ^ J := by exact_mod_cast Nat.factorial_le_pow J
    have hJq : (2 / ‖q‖) * (J : ℝ) ≤ 2 * p := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hqpos]
      linarith
    have hpow : (2 / ‖q‖) ^ J * (J : ℝ) ^ J ≤ (2 * p) ^ J := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (div_nonneg two_pos.le hqpos.le) (Nat.cast_nonneg J)) hJq J
    have hK2 : K₀ * (2 * p) ≤ 1 / 2 := by linarith
    calc K₀ ^ (J + 1) * (J.factorial : ℝ) * (2 / ‖q‖) ^ J
        = K₀ ^ (J + 1) * ((2 / ‖q‖) ^ J * (J.factorial : ℝ)) := by ring
      _ ≤ K₀ ^ (J + 1) * ((2 / ‖q‖) ^ J * (J : ℝ) ^ J) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfac
            (pow_nonneg (div_nonneg two_pos.le hqpos.le) _)) (pow_nonneg hK₀.le _)
      _ ≤ K₀ ^ (J + 1) * (2 * p) ^ J :=
          mul_le_mul_of_nonneg_left hpow (pow_nonneg hK₀.le _)
      _ = K₀ * (K₀ * (2 * p)) ^ J := by ring
      _ ≤ K₀ * (1 / 2) ^ J :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hK₀.le (by linarith)) hK2 J)
            hK₀.le
  have hB2 : G₀ * ((m : ℝ) + 1) * (1 / 2) ^ m ≤
      G₀ * ((2 / Real.log 2) * Real.exp (-(Real.log 2 / 2) * m)) := by
    have := mul_le_mul_of_nonneg_left (nat_add_one_mul_half_pow_le m) hG₀pos.le
    calc G₀ * ((m : ℝ) + 1) * (1 / 2) ^ m = G₀ * (((m : ℝ) + 1) * (1 / 2) ^ m) := by ring
      _ ≤ _ := this
  have hB3 : K₀ * (1 / 2) ^ J ≤ K₀ * Real.exp (-(dec * ‖q‖)) := by
    rw [half_pow_eq_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK₀.le
    have h1 : dec * ‖q‖ ≤ Real.log 2 * p / 2 * ‖q‖ := mul_le_mul_of_nonneg_right hdec1 hqpos.le
    have h2 : Real.log 2 * (p * ‖q‖ / 2) ≤ Real.log 2 * J :=
      mul_le_mul_of_nonneg_left hJge hL.le
    linarith
  have hB4 : G₀ * ((2 / Real.log 2) * Real.exp (-(Real.log 2 / 2) * m)) ≤
      G₀ * ((2 / Real.log 2) * Real.exp (-(dec * ‖q‖))) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (div_pos two_pos hL).le) hG₀pos.le
    have h3 : dec * ‖q‖ ≤ Real.log 2 / 2 * min (ε / 4) (p / 2) * ‖q‖ :=
      mul_le_mul_of_nonneg_right hdec2 hqpos.le
    have h4 : Real.log 2 / 2 * (min (ε / 4) (p / 2) * ‖q‖) ≤ Real.log 2 / 2 * (m : ℝ) :=
      mul_le_mul_of_nonneg_left hmge (div_pos hL two_pos).le
    linarith
  calc K₀ ^ (J + 1) * (J.factorial : ℝ) * (2 / ‖q‖) ^ J + G₀ * ((m : ℝ) + 1) * (1 / 2) ^ m
      ≤ K₀ * Real.exp (-(dec * ‖q‖)) + G₀ * ((2 / Real.log 2) * Real.exp (-(dec * ‖q‖))) :=
        add_le_add (hB1.trans hB3) (hB2.trans hB4)
    _ = (K₀ + G₀ * (2 / Real.log 2)) * Real.exp (-(dec * ‖q‖)) := by ring

end Hilbert16.AdditiveA
