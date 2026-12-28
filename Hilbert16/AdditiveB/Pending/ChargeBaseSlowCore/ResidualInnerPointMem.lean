import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveA.Pending.PolygonObstacle
import Hilbert16.AdditiveB.ChargeBaseFlow
import Hilbert16.AdditiveB.ChargeCoreFraction
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.AdditiveB.ComplexPassage
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualInnerDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveExtendedPolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # The inner point lies in the parameter domain of every admissible pair of moduli -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom InnerValid chargeArguments)
open scoped BigOperators

/-- Linear estimate for the obstacle condition of the polygon: the coefficient `c` of the modulus `p` is at most half the
tilt, and the sign-adjusted imaginary part `y` satisfies `-(α re) < y` with `p ≤ re + |y|`. -/
private lemma residualInnerObstacle_aux {tilt α c p re y : ℝ} (htilt : 0 < tilt) (htilt1 : tilt < 1 / 8)
    (hαt : α ≤ tilt / 64) (hct : c ≤ tilt / 2) (hre : 0 < re)
    (hp : 0 ≤ p) (hpy : p ≤ re + |y|) (hy : -(α * re) < y) :
    c * p - tilt * re < y := by
  have hα1 : α ≤ 1 / 512 := by linarith
  rcases le_or_gt 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0] at hpy
    have h1 : c * p ≤ tilt / 2 * (re + y) := mul_le_mul hct hpy hp (by linarith)
    have h2 : 0 ≤ y * (1 - tilt / 2) := mul_nonneg hy0 (by linarith)
    have h3 : 0 < tilt * re := mul_pos htilt hre
    nlinarith
  · rw [abs_of_neg hy0] at hpy
    have hpy' : p ≤ (1 + α) * re := by nlinarith
    have h1 : c * p ≤ tilt / 2 * ((1 + α) * re) := mul_le_mul hct hpy' hp (by linarith)
    have hk : α ≤ tilt / 2 * (1 - α) := by nlinarith [mul_le_mul_of_nonneg_left hα1 htilt.le]
    have h2 : α * re ≤ tilt / 2 * (1 - α) * re := mul_le_mul_of_nonneg_right hk hre.le
    nlinarith

/-- The modulus of `exp (-e log w)` for a rational exponent `e` and `w ≠ 0` is `‖w‖ ^ (-e)`. -/
private lemma residual_norm_exp_neg_mul_log_eq {e : ℚ} {w : ℂ} (hw : w ≠ 0) :
    ‖Complex.exp (-((e : ℚ) : ℂ) * Complex.log w)‖ = ‖w‖ ^ (-(e : ℝ)) := by
  rw [Complex.norm_exp, Real.rpow_def_of_pos (norm_pos_iff.2 hw)]
  congr 1
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im,
    Complex.log_re]
  ring

/-- The positive power of the profile ratio carried by a slow amplitude, for a nonnegative exponent,
is the real number `d e`. -/
private lemma residualPositivePower_cast (S : AdditiveBSpec) (j : Fin S.slow.count)
    (hj : 0 ≤ S.slow.exponent j) :
    ((residualPositivePower S j : ℕ) : ℝ) =
      (additiveBDenominator S : ℝ) * ((S.slow.exponent j : ℚ) : ℝ) := by
  have hden : (S.slow.exponent j).den ∣ additiveBDenominator S := by
    unfold additiveBDenominator
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _) _
  obtain ⟨k, hk⟩ := hden
  have hkey : S.slow.exponent j * (additiveBDenominator S : ℚ) =
      ((((S.slow.exponent j).num * (k : ℤ)) : ℤ) : ℚ) := by
    rw [hk]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  have hnn : 0 ≤ (S.slow.exponent j).num * (k : ℤ) :=
    mul_nonneg (Rat.num_nonneg.2 hj) (by positivity)
  have hN : ((residualPositivePower S j : ℕ) : ℤ) = (S.slow.exponent j).num * (k : ℤ) := by
    unfold residualPositivePower
    rw [hkey, Rat.num_intCast, Int.toNat_of_nonneg hnn]
  have hQ : ((residualPositivePower S j : ℕ) : ℚ) =
      S.slow.exponent j * (additiveBDenominator S : ℚ) := by
    rw [hkey]
    exact_mod_cast hN
  have hR := congrArg (fun q : ℚ => (q : ℝ)) hQ
  push_cast at hR
  linarith

/-- The positive slot of the inner point: if `‖z‖ ^ d R ≤ M ‖q‖`, then the modulus of
`z ^ N exp(-e log q) R^e` is at most `M ^ e`, where `N = d e`. -/
private lemma residualSlot_norm_le {z q : ℂ} {N d : ℕ} {R M : ℝ} {e : ℚ} (hq : q ≠ 0) (hR : 0 < R)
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
  rw [norm_mul, norm_pow, residual_norm_exp_neg_mul_log_eq hq, ← hkey]
  exact Real.rpow_le_rpow hX0 hXM he

/-- Each slow exponent is at most the natural bound of the room data. -/
private lemma residual_exponent_abs_le_room (S : AdditiveBSpec) (j : Fin S.slow.count) :
    |((S.slow.exponent j : ℚ) : ℝ)| ≤
      (additiveBRoomExponentBound (additiveBRoomData S) : ℝ) := by
  have hceil : ⌈|((S.slow.exponent j : ℚ) : ℝ)|⌉₊ ≤
      ∑ i : Fin S.slow.count, ⌈|((S.slow.exponent i : ℚ) : ℝ)|⌉₊ :=
    Finset.single_le_sum
      (f := fun i : Fin S.slow.count => ⌈|((S.slow.exponent i : ℚ) : ℝ)|⌉₊)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hsum : ∑ i : Fin S.slow.count, ⌈|((S.slow.exponent i : ℚ) : ℝ)|⌉₊ ≤
      additiveBRoomExponentBound (additiveBRoomData S) := by
    rw [additiveBRoomExponentBound]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  exact (Nat.le_ceil _).trans (Nat.cast_le.2 (hceil.trans hsum))

/-- The room-data denominator is the common denominator of the model. -/
private lemma residual_room_denominator (S : AdditiveBSpec) :
    additiveBRoomDenominator (additiveBRoomData S) = additiveBDenominator S := by
  unfold additiveBRoomDenominator additiveBDenominator additiveBRoomData
  rfl

set_option maxHeartbeats 2000000 in
/-- On the domain of the inner factors, for every admissible inner modulus and an outer modulus at most twice the anchor (or four times
the inner endpoint), the inner point with any state of the state room lies in the parameter domain of the residual transformation; the
endpoint has positive real part and lies below the outer modulus, and the left amplitudes are below an eighth of the formal fast radius.
Proof sketch (as `AdditiveA.innerPoint_mem`). Inner room of `q₀` for the clock `q / 2` (`‖q‖/4 < q₀ < ‖q‖`; polygon: the angle
condition with `α₀ ≤ tilt / 64`, `0 < re q`); the endpoint `q` in the lateral domain of `(q₀, R₀)` (`‖q‖ < R₀`: `4 q₀ < R₀`); the profile box at
`R₀`: positive amplitudes `|χ| |z|^{d e} ‖q‖^{-e} R₀^{e} ≤ |χ| (|z|^d R'/‖q‖)^e (R₀/R')^e < |χ| 256^e` (cap `128`, `R₀ ≤ 2 R'`; or `|z| < 2r`,
`R₀ ≤ 4 ‖q‖`: `(2r)^{de} 4^e`), below `T.profileRadius` by the core fraction (`additiveBChargeCoreFraction` divides the room fraction by
`(8 r)^{d (1 + E)}`) and `8 P.profileRadius < A.formal.profileRadius < T.profileRadius / 8`; negative amplitudes `|χ| 2^{|e|}`, correction
`2 |δ|`; ordinary parameters within `7/4 c' P.ordinaryRadius < T.parameterRadius`. Left amplitudes: `‖e‖ < 7/4 c' A.formal.fastRadius`,
`c' ≤ 1 / 4096`. Source: `06-additive.tex:666–694,1160–1166`. -/
theorem residualInnerPoint_mem
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) :
    let d := additiveBDenominator S
    let r := additiveBChargeRadius d
    let θ₀ := additiveBChargeTheta0 Pc
    let α₀ := additiveBChargeAngle0 Pc
    let room := additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    ∀ (R' q₀ R₀ : ℝ) (q z : ℂ) (w : ComplexSpace a) (u : ℂ), InnerValid θ₀ α₀ upper d r R' q z → w ∈ room →
      ResidualInnerAdmissible T q q₀ R₀ → (R₀ ≤ 2 * R' ∨ R₀ ≤ 4 * ‖q‖) → ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius →
        residualInnerPoint S q z (additiveBComplexBounded C w) u ∈
            additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius T.stateRadius upper q₀ R₀ ∧
          0 < q.re ∧ 0 < (q / 2).re ∧ ‖q‖ < R₀ ∧ ‖(additiveBComplexBounded C w).2.2.1‖ < A.formal.fastRadius / 8 := by
  intro d r θ₀ α₀ room R' q₀ R₀ q z w u hz hw hadm hcase hu
  unfold InnerValid at hz
  obtain ⟨hqin, -, hzr, hzd⟩ := hz
  obtain ⟨hθq, hyq⟩ : θ₀ < q.re ∧ -(α₀ * q.re) < (if upper then q.im else -q.im) := hqin
  unfold ResidualInnerAdmissible at hadm
  obtain ⟨-, hq4, hqq₀, h4⟩ := hadm
  have hθ3 : (3 : ℝ) ≤ θ₀ := by
    have hθdef : θ₀ = additiveBChargeTheta0 Pc := rfl
    rw [hθdef, additiveBChargeTheta0]
    exact le_max_left _ _
  have hα₀t : α₀ ≤ T.geometry.tilt / 64 := by
    have hαdef : α₀ = additiveBChargeAngle0 Pc := rfl
    rw [hαdef]
    exact (additiveBChargeAngle0_le_angle Pc).trans Pc.angle_small
  have hq0 : 0 < q₀ := by linarith
  have hq_re : 0 < q.re := by linarith
  have hqpos : 0 < ‖q‖ := by linarith [Complex.re_le_norm q]
  have hqne : q ≠ 0 := norm_pos_iff.1 hqpos
  have hqR : ‖q‖ < R₀ := by linarith
  have hR0 : 0 < R₀ := by linarith
  have hd1 : 1 ≤ d := additiveBDenominator_pos S
  have hr_def : r = 16 * (d : ℝ) + 32 := rfl
  have hr32 : (32 : ℝ) ≤ r := by
    rw [hr_def]
    exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (Nat.cast_nonneg (α := ℝ) d))
  have hrpos : 0 < r := by linarith
  let M : ℝ := (8 * r) ^ d
  let E : ℕ := additiveBRoomExponentBound (additiveBRoomData S)
  let Kap : ℝ := M ^ E
  have hM1 : 1 ≤ M := one_le_pow₀ (by linarith : (1 : ℝ) ≤ 8 * r)
  have hM256 : 256 ≤ M := by
    have hbase : (256 : ℝ) ≤ 8 * r := by linarith
    have hpow : 8 * r ≤ (8 * r) ^ d :=
      le_self_pow₀ (by linarith : (1 : ℝ) ≤ 8 * r) (by omega : d ≠ 0)
    exact hbase.trans hpow
  have hK1 : 1 ≤ Kap := one_le_pow₀ hM1
  have hK0 : 0 ≤ Kap := by linarith
  have hEb : ∀ j : Fin S.slow.count, |((S.slow.exponent j : ℚ) : ℝ)| ≤ (E : ℝ) :=
    fun j => residual_exponent_abs_le_room S j
  have hcc' : c' ≤ additiveBChargeRoomFraction (additiveBRoomData S) /
      (8 * r) ^ (d * (1 + E)) := by
    have hcore := hcc
    rw [additiveBChargeCoreFraction] at hcore
    have hden : additiveBRoomDenominator (additiveBRoomData S) = d :=
      (residual_room_denominator S).trans (by rfl)
    have hExp : additiveBRoomExponentBound (additiveBRoomData S) = E := rfl
    have hrEq : additiveBChargeRadius d = r := rfl
    rw [hden, hExp, hrEq] at hcore
    exact hcore
  have hpF : additiveBChargeRoomFraction (additiveBRoomData S) ≤ 1 / 4096 := by
    unfold additiveBChargeRoomFraction
    exact min_le_left _ _
  have hQpos : 0 < (8 * r) ^ (d * (1 + E)) := by positivity
  have hcQ : c' * (8 * r) ^ (d * (1 + E)) ≤
      additiveBChargeRoomFraction (additiveBRoomData S) :=
    (le_div_iff₀ hQpos).1 hcc'
  have hQ : (8 * r) ^ (d * (1 + E)) = Kap * M := by
    have hsum : d * (1 + E) = d * E + d := by ring
    calc (8 * r) ^ (d * (1 + E))
        = (8 * r) ^ (d * E + d) := by rw [hsum]
      _ = (8 * r) ^ (d * E) * (8 * r) ^ d := pow_add _ _ _
      _ = ((8 * r) ^ d) ^ E * (8 * r) ^ d := by rw [pow_mul]
      _ = M ^ E * M := by rfl
      _ = Kap * M := by rfl
  have hcK : c' * Kap ≤ 1 / 4096 := by
    have h1 : c' * Kap ≤ c' * (Kap * M) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hK0 hM1) hc'.le
    rw [hQ] at hcQ
    linarith [hpF]
  have hc'4096 : c' ≤ 1 / 4096 := by
    have : c' ≤ c' * Kap := le_mul_of_one_le_right hc'.le hK1
    linarith
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ,
      m = min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) := ⟨_, rfl⟩
  have hm_pos : 0 < m := by
    rw [hmdef]
    exact lt_min
      (lt_min (lt_min P.profileRadius_positive A.formal.fastRadius_positive)
        T.geometry.tilt_positive)
      (mul_pos (div_pos P.ordinaryRadius_positive T.stateRadius_positive)
        A.formal.fastRadius_positive)
  have hm_P : m ≤ P.profileRadius := by
    rw [hmdef]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hm_fast : m ≤ A.formal.fastRadius := by
    rw [hmdef]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hPL : 64 * P.profileRadius < T.profileRadius := by
    linarith [P.profile_inside, A.formal.profileRoom]
  have hPo : 64 * P.ordinaryRadius < T.parameterRadius := by
    have hord := A.formal.ordinaryRoom
    rw [lt_min_iff] at hord
    linarith [P.ordinary_inside, hord.1]
  have hρ0 : 0 ≤ 7 / 4 * (c' * m) := by positivity
  have hrK : 7 / 4 * (c' * m) * Kap < m := by
    have hmul : c' * Kap * m ≤ (1 / 4096) * m :=
      mul_le_mul_of_nonneg_right hcK hm_pos.le
    have hassoc : 7 / 4 * (c' * m) * Kap = 7 / 4 * (c' * Kap * m) := by ring
    nlinarith
  have hmT : m < T.profileRadius := by
    nlinarith [hPL, hm_P, P.profileRadius_positive]
  have hslotBound : 7 / 4 * (c' * m) * Kap < T.profileRadius := by
    nlinarith
  have hroom : room = additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)) := rfl
  have hwbox : additiveBComplexBounded C w ∈ additiveBBoundedBox S
      (7 / 4 * (c' * m)) (7 / 4 * (c' * P.ordinaryRadius))
      (7 / 4 * (c' * P.ordinaryRadius)) := by
    rw [hroom, additiveBChargeRoom, Set.mem_preimage, ← hmdef] at hw
    exact hw
  set y := additiveBComplexBounded C w
  rw [additiveBBoundedBox, Set.mem_ofPred_eq] at hwbox
  obtain ⟨hδ, hχ, hLeft, -, -, hη⟩ := hwbox
  have hχj : ∀ j : Fin S.slow.count, ‖y.2.1 j‖ < 7 / 4 * (c' * m) := fun j =>
    (norm_le_pi_norm y.2.1 j).trans_lt hχ
  have hleft : ‖y.2.2.1‖ < A.formal.fastRadius / 8 := by
    have hfast : 0 < A.formal.fastRadius := A.formal.fastRadius_positive
    have hcm : c' * m ≤ (1 / 4096) * A.formal.fastRadius :=
      (mul_le_mul_of_nonneg_right hc'4096 hm_pos.le).trans
        (mul_le_mul_of_nonneg_left hm_fast (by norm_num))
    have hnum : 7 / 4 * (c' * m) ≤ 7 / 4 * ((1 / 4096) * A.formal.fastRadius) :=
      mul_le_mul_of_nonneg_left hcm (by norm_num)
    have hcoef : 7 / 4 * ((1 / 4096) * A.formal.fastRadius) < A.formal.fastRadius / 8 := by
      have hrewrite : 7 / 4 * ((1 / 4096) * A.formal.fastRadius) =
          (7 / 16384) * A.formal.fastRadius := by ring
      have hdiv : A.formal.fastRadius / 8 = (1 / 8) * A.formal.fastRadius := by ring
      rw [hrewrite, hdiv]
      exact mul_lt_mul_of_pos_right (by norm_num) hfast
    exact (hLeft.trans_le hnum).trans hcoef
  have hzM : ‖z‖ ^ d * R₀ ≤ M * ‖q‖ := by
    rcases hcase with h | h
    · have h1 : ‖z‖ ^ d * R₀ ≤ ‖z‖ ^ d * (2 * R') :=
        mul_le_mul_of_nonneg_left h (by positivity)
      have h3 : (256 : ℝ) * ‖q‖ ≤ M * ‖q‖ := mul_le_mul_of_nonneg_right hM256 hqpos.le
      linarith
    · have h1 : ‖z‖ ^ d * R₀ ≤ ‖z‖ ^ d * (4 * ‖q‖) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      have h2 : ‖z‖ ^ d ≤ (2 * r) ^ d :=
        pow_le_pow_left₀ (norm_nonneg z) (le_of_lt hzr) d
      have h3 : ‖z‖ ^ d * (4 * ‖q‖) ≤ (2 * r) ^ d * (4 * ‖q‖) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      have h4 : 4 * (2 * r) ^ d ≤ (8 * r) ^ d := by
        have hfac : (8 * r) ^ d = 4 ^ d * (2 * r) ^ d := by
          rw [← mul_pow]
          ring_nf
        have h4d : (4 : ℝ) ≤ 4 ^ d := by
          calc (4 : ℝ) = 4 ^ 1 := by norm_num
            _ ≤ 4 ^ d := pow_le_pow_right₀ (by norm_num) hd1
        rw [hfac]
        exact mul_le_mul_of_nonneg_right h4d (by positivity)
      have h5 : (4 * (2 * r) ^ d) * ‖q‖ ≤ (8 * r) ^ d * ‖q‖ :=
        mul_le_mul_of_nonneg_right h4 hqpos.le
      change ‖z‖ ^ d * R₀ ≤ (8 * r) ^ d * ‖q‖
      linarith
  have hyabs : |(if upper then q.im else -q.im)| = |q.im| := by cases upper <;> simp
  have hpyq : q₀ ≤ q.re + |(if upper then q.im else -q.im)| := by
    have hn := Complex.norm_le_abs_re_add_abs_im q
    rw [abs_of_pos hq_re] at hn
    rw [hyabs]
    linarith
  have hobs_small : T.geometry.obstacle < T.geometry.tilt / 4 := T.geometry.obstacle_small
  have htilt_pos : 0 < T.geometry.tilt := T.geometry.tilt_positive
  have hct : T.geometry.obstacle ≤ T.geometry.tilt / 2 := by
    have hquarter : T.geometry.tilt / 4 ≤ T.geometry.tilt / 2 := by linarith
    exact le_trans hobs_small.le hquarter
  have hct2 : 2 * T.geometry.obstacle ≤ T.geometry.tilt / 2 := by linarith
  have hob_q : T.geometry.obstacle * q₀ - T.geometry.tilt * |q.re| <
      (if upper then q.im else -q.im) := by
    rw [abs_of_pos hq_re]
    exact residualInnerObstacle_aux T.geometry.tilt_positive T.geometry.tilt_small hα₀t
      hct hq_re hq0.le hpyq hyq
  have hpoly_q : q ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
      T.geometry.tilt q₀ R₀ upper :=
    Hilbert16.AdditiveA.mem_additivePolygon_of_obstacle T.geometry.factor_large
      T.geometry.slope_large hR0 (by linarith) hob_q
  have hnhalf : ‖q / 2‖ = ‖q‖ / 2 := by
    rw [norm_div]
    norm_num
  have hob_half : T.geometry.obstacle * q₀ - T.geometry.tilt * |(q / 2).re| <
      (if upper then (q / 2).im else -(q / 2).im) := by
    simp only [Complex.div_ofNat_re, Complex.div_ofNat_im]
    rw [abs_of_pos (by linarith : (0 : ℝ) < q.re / 2)]
    have hA := residualInnerObstacle_aux (c := 2 * T.geometry.obstacle)
      T.geometry.tilt_positive T.geometry.tilt_small hα₀t
      hct2 hq_re hq0.le hpyq hyq
    have hyh : (if upper then q.im / 2 else -(q.im / 2)) =
        (if upper then q.im else -q.im) / 2 := by
      split_ifs <;> ring
    rw [hyh]
    linarith
  have hpoly_half : q / 2 ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
      T.geometry.tilt q₀ R₀ upper :=
    Hilbert16.AdditiveA.mem_additivePolygon_of_obstacle T.geometry.factor_large
      T.geometry.slope_large hR0 (by rw [hnhalf]; linarith) hob_half
  have hinner : q / 2 ∈ T.geometry.innerRoom upper q₀ R₀ := by
    unfold AdditiveLateralGeometry.innerRoom
    rw [Set.mem_ofPred_eq]
    refine ⟨hpoly_half, ?_, ?_⟩
    · rw [hnhalf]; linarith
    · rw [hnhalf]; linarith
  have hdom : q ∈ T.geometry.domain upper q₀ R₀ := by
    unfold AdditiveLateralGeometry.domain additiveExtendedPolygon
    exact Or.inl (Or.inl hpoly_q)
  have hbox : ∀ i : Fin (S.slow.count + 1),
      ‖residualInnerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension i) *
        (if 0 < additiveSlowWeight S.slow i then
          (((Real.rpow R₀ (additiveSlowWeight S.slow i : ℝ)) : ℝ) : ℂ) else 1)‖ <
        T.profileRadius := by
    intro i
    induction i using Fin.addCases with
    | left j =>
      have hwj : additiveSlowWeight S.slow (Fin.castAdd 1 j) = S.slow.exponent j := by
        simp [additiveSlowWeight]
      have hamp : residualInnerAmplitudes S q z y
          (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 j)) =
          y.2.1 j * (if S.slow.exponent j < 0 then
            Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log 2)
          else z ^ residualPositivePower S j *
            Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q)) := by
        simp only [residualInnerAmplitudes, Fin.append_left]
      rw [hamp, hwj]
      rcases lt_or_ge (S.slow.exponent j) 0 with he | he
      · have hF : ¬ (0 < S.slow.exponent j) := not_lt.2 he.le
        have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [if_pos he, if_neg hF, mul_one, norm_mul,
          residual_norm_exp_neg_mul_log_eq (w := 2) two_ne_zero, h2]
        have hE2 : (2 : ℝ) ^ (-((S.slow.exponent j : ℚ) : ℝ)) ≤ Kap := by
          have h1 : (2 : ℝ) ^ (-((S.slow.exponent j : ℚ) : ℝ)) ≤ (2 : ℝ) ^ (E : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by linarith [neg_le_abs ((S.slow.exponent j : ℚ) : ℝ), hEb j])
          rw [Real.rpow_natCast] at h1
          have h2' : (2 : ℝ) ^ E ≤ M ^ E := pow_le_pow_left₀ (by norm_num) (by linarith) E
          exact h1.trans h2'
        have hχK : ‖y.2.1 j‖ * (2 : ℝ) ^ (-((S.slow.exponent j : ℚ) : ℝ)) ≤
            7 / 4 * (c' * m) * Kap :=
          mul_le_mul (hχj j).le hE2 (by positivity) hρ0
        linarith
      · have hnn : ¬ (S.slow.exponent j < 0) := not_lt.2 he
        have he' : (0 : ℝ) ≤ ((S.slow.exponent j : ℚ) : ℝ) := Rat.cast_nonneg.2 he
        have hF : (if 0 < S.slow.exponent j then
              ((Real.rpow R₀ ((S.slow.exponent j : ℚ) : ℝ) : ℝ) : ℂ) else 1) =
            ((Real.rpow R₀ ((S.slow.exponent j : ℚ) : ℝ) : ℝ) : ℂ) := by
          rcases he.eq_or_lt with h0 | hpos
          · rw [← h0]; simp
          · rw [if_pos hpos]
        set slot := z ^ residualPositivePower S j *
          Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q) with hslot
        have hFnn : (0 : ℝ) ≤ Real.rpow R₀ ((S.slow.exponent j : ℚ) : ℝ) :=
          Real.rpow_nonneg hR0.le _
        rw [if_neg hnn, hF, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hFnn]
        have hslotle := residualSlot_norm_le (z := z) (q := q)
          (N := residualPositivePower S j) (d := d) (R := R₀) (M := M)
          (e := S.slow.exponent j) hqne hR0 he' (residualPositivePower_cast S j he) hzM
        have hMe : M ^ ((S.slow.exponent j : ℚ) : ℝ) ≤ Kap := by
          have hEj : ((S.slow.exponent j : ℚ) : ℝ) ≤ (E : ℝ) := (le_abs_self _).trans (hEb j)
          have hKap : Kap = M ^ E := rfl
          rw [hKap, ← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hM1 hEj
        have hprod : ‖slot‖ * Real.rpow R₀ ((S.slow.exponent j : ℚ) : ℝ) ≤ Kap :=
          hslotle.trans hMe
        have hmul : ‖y.2.1 j‖ * (‖slot‖ * Real.rpow R₀ ((S.slow.exponent j : ℚ) : ℝ)) ≤
            7 / 4 * (c' * m) * Kap :=
          mul_le_mul (hχj j).le hprod (by positivity) hρ0
        rw [mul_assoc]
        linarith
    | right k =>
      obtain rfl : k = 0 := Subsingleton.elim _ _
      have hw_last : additiveSlowWeight S.slow (Fin.natAdd S.slow.count 0) = -1 := by
        simp [additiveSlowWeight]
      have hamp : residualInnerAmplitudes S q z y
          (Fin.castAdd S.ordinaryDimension (Fin.natAdd S.slow.count 0)) = 2 * y.1 := by
        simp only [residualInnerAmplitudes, Fin.append_left, Fin.append_right]
      rw [hamp, hw_last, if_neg (by norm_num), mul_one, norm_mul]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2]
      have h2δ : 2 * ‖y.1‖ < 2 * (7 / 4 * (c' * m)) := by linarith
      have h2m : 2 * (7 / 4 * (c' * m)) ≤ 2 * (7 / 4 * ((1 / 4096) * m)) := by
        have hcm : c' * m ≤ (1 / 4096) * m :=
          mul_le_mul_of_nonneg_right hc'4096 hm_pos.le
        have := mul_le_mul_of_nonneg_left hcm (by norm_num : (0 : ℝ) ≤ 7 / 4)
        linarith
      have h2T : 2 * (7 / 4 * ((1 / 4096) * m)) < T.profileRadius := by
        nlinarith [hmT, hm_pos]
      linarith
  have hprof : ‖(fun i : Fin (S.slow.count + 1) =>
      residualInnerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension i) *
        (if 0 < additiveSlowWeight S.slow i then
          (((Real.rpow R₀ (additiveSlowWeight S.slow i : ℝ)) : ℝ) : ℂ) else 1))‖ <
      T.profileRadius :=
    (pi_norm_lt_iff T.profileRadius_positive).2 hbox
  have hpar_eq : (fun i : Fin S.ordinaryDimension =>
      residualInnerAmplitudes S q z y (Fin.natAdd (S.slow.count + 1) i)) = y.2.2.2.2.2 := by
    funext i
    simp only [residualInnerAmplitudes, Fin.append_right]
  have hpar : ‖(fun i : Fin S.ordinaryDimension =>
      residualInnerAmplitudes S q z y (Fin.natAdd (S.slow.count + 1) i)) -
        complexify S.parameterCenter‖ < T.parameterRadius := by
    rw [hpar_eq]
    have hcm : c' * P.ordinaryRadius ≤ (1 / 4096) * P.ordinaryRadius :=
      mul_le_mul_of_nonneg_right hc'4096 P.ordinaryRadius_positive.le
    have hnum : 7 / 4 * (c' * P.ordinaryRadius) ≤
        7 / 4 * ((1 / 4096) * P.ordinaryRadius) :=
      mul_le_mul_of_nonneg_left hcm (by norm_num)
    have h8 : 7 / 4 * ((1 / 4096) * P.ordinaryRadius) < T.parameterRadius := by
      nlinarith [hPo, P.ordinaryRadius_positive]
    linarith
  have hhalf_re : 0 < (q / 2).re := by
    rw [Complex.div_ofNat_re]
    linarith
  have hbox_mem : residualInnerAmplitudes S q z y ∈ radialProfileBox S.slow
      (complexify S.parameterCenter) T.profileRadius T.parameterRadius R₀ := by
    unfold radialProfileBox
    rw [Set.mem_ofPred_eq]
    exact ⟨hprof, hpar⟩
  refine ⟨?_, hq_re, hhalf_re, hqR, hleft⟩
  unfold additiveBParameterDomain residualInnerPoint
  rw [Set.mem_ofPred_eq]
  exact ⟨hinner, hdom, hbox_mem, hu⟩

end Hilbert16.AdditiveB
