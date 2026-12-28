import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageExistence
import Hilbert16.AdditiveA.PassageRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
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
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # The inner point in the parameter domain -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- Linear estimate for the obstacle condition of the polygon: the coefficient `c` of the modulus `p` is at most half the
tilt, and the sign-adjusted imaginary part `y` satisfies `-(α re) < y` with `p ≤ re + |y|`. -/
private lemma innerObstacle_aux {tilt α c p re y : ℝ} (htilt : 0 < tilt) (htilt1 : tilt < 1 / 8)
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

/-- A point of the right half-plane whose norm is below `R` and whose sign-adjusted imaginary part satisfies the
obstacle inequality lies in the polygon. -/
private lemma mem_additivePolygon_of_norm_lt {factor slope obstacle tilt p R : ℝ} {upper : Bool} {w : ℂ}
    (hf : 8 < factor) (hs : 2 < slope) (hR : ‖w‖ < R)
    (hob : obstacle * p - tilt * |w.re| < (if upper then w.im else -w.im)) :
    w ∈ additivePolygon factor slope obstacle tilt p R upper := by
  have hre := Complex.abs_re_le_norm w
  have him := Complex.abs_im_le_norm w
  have hR0 : 0 < R := lt_of_le_of_lt (norm_nonneg w) hR
  have hwR : |w.re| < R := lt_of_le_of_lt hre hR
  have hwI : |w.im| < R := lt_of_le_of_lt him hR
  have h8 : 8 * R < factor * R := by nlinarith
  have hfR : R < factor * R := by linarith
  have hX : 7 * R < factor * R - |w.re| := by linarith
  have hY : 14 * R < slope * (factor * R - |w.re|) := by
    nlinarith [mul_lt_mul_of_pos_right hs (by linarith : (0:ℝ) < factor * R - |w.re|)]
  refine ⟨?_, ?_, ?_, hob⟩
  · linarith [neg_abs_le w.re]
  · linarith [le_abs_self w.re]
  · linarith

/-- The modulus of `exp (-e log w)` for a rational exponent `e` and `w ≠ 0` is `‖w‖ ^ (-e)`. -/
private lemma norm_exp_neg_mul_log_eq {e : ℚ} {w : ℂ} (hw : w ≠ 0) :
    ‖Complex.exp (-((e : ℚ) : ℂ) * Complex.log w)‖ = ‖w‖ ^ (-(e : ℝ)) := by
  rw [Complex.norm_exp, Real.rpow_def_of_pos (norm_pos_iff.2 hw)]
  congr 1
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im,
    Complex.log_re]
  ring

/-- The positive power of the profile ratio carried by a slow amplitude, for a nonnegative exponent,
is the real number `d e`. -/
private lemma innerPositivePower_cast (S : AdditiveASpec) (j : Fin S.slow.count)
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

/-- The positive slot of the inner point: if `‖z‖ ^ d R ≤ M ‖q‖`, then the modulus of
`z ^ N exp(-e log q) R^e` is at most `M ^ e`, where `N = d e`. -/
private lemma innerSlot_norm_le {z q : ℂ} {N d : ℕ} {R M : ℝ} {e : ℚ} (hq : q ≠ 0) (hR : 0 < R)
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
  rw [norm_mul, norm_pow, norm_exp_neg_mul_log_eq hq, ← hkey]
  exact Real.rpow_le_rpow hX0 hXM he

/-- The room of the exponent: each `|e_j|` is at most the natural bound of the room data. -/
private lemma exponent_abs_le_room (S : AdditiveASpec) (j : Fin S.slow.count) :
    |((S.slow.exponent j : ℚ) : ℝ)| ≤ (additiveARoomExponentBound (additiveARoomData S) : ℝ) := by
  have h1 : ⌈|((S.slow.exponent j : ℚ) : ℝ)|⌉₊ ≤ additiveARoomExponentBound (additiveARoomData S) :=
    Finset.single_le_sum (f := fun j : Fin S.slow.count => ⌈|((S.slow.exponent j : ℚ) : ℝ)|⌉₊)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  exact (Nat.le_ceil _).trans (by exact_mod_cast h1)

/-- On the domain of the inner factors, every admissible inner modulus for an outer modulus `R₀ ≤ 2 R'` (ratio cap at `R'`)
or `R₀ ≤ 4 ‖q‖` puts the inner point into the parameter domain of the lateral construction, with endpoint of positive real
part and modulus at most `R₀`, and the state in the inverse disk.
Proof sketch: `x = (q/2, q, a')`. Inner room of `q₀`: `‖q/2‖ ∈ (q₀/2, 2 q₀)` from `‖q‖/4 < q₀ < ‖q‖`; `q/2` and `q` in the
polygon: `|Im| < slope (factor R₀ - |Re|)` since `‖q‖ < R₀ ≤ factor R₀ / 8`, and the obstacle condition from `q₀ ≤ 3 ‖q/2‖`,
`obstacle < tilt / 4` and `-(α₀ Re q) < ±Im q`, `α₀ ≤ tilt/64` (both signs of `Im q`). `Re q > θ₀ > 0`. Box at `R₀`: positive
slots `‖χ‖ ‖z‖^{d e} ‖q‖^{-e} R₀^e < ‖χ‖ 256^e` (cap: `‖z‖^d R₀ ≤ 2 ‖z‖^d R' < 256 ‖q‖`) or `≤ ‖χ‖ (2 r)^{d e} 4^e ≤ ‖χ‖ (8 r)^{d E}`;
negative `‖χ‖ 2^{|e|}`, correction `2 ‖δ‖`; all below `L.profileRadius` by the core fraction
(`‖χ‖, ‖δ‖ < 7/4 c' m`, `c' ≤ (1/2000) (8 r)^{-d (1 + E)}`, `m ≤ P.profileRadius < L.profileRadius / 64`, `8 r ≥ 384`); parameters
within `7/4 c' P.parameterRadius < L.parameterRadius`; state `‖v‖ < 7/4 c' fiberRadius < stateRadius / 8`.
Source: `06-additive.tex:193–228,1077–1078`. -/
theorem innerPoint_mem {S : AdditiveASpec}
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
    ∀ (R R' q₀ R₀ : ℝ) (q z : ℂ) (w : ComplexSpace a), InnerValid θ₀ α₀ upper d r R' q z → w ∈ room →
      InnerAdmissible L q q₀ R₀ → (R₀ ≤ 2 * R' ∨ R₀ ≤ 4 * ‖q‖) →
        innerPoint S q z (additiveAComplexBoundedCLM C w) ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q₀ R₀ ∧
          0 < q.re ∧ 0 < (q / 2).re ∧ ‖q‖ < R₀ ∧ ‖(additiveAComplexBoundedCLM C w).2.2.1‖ < L.stateRadius / 8 := by
  intro d r room R R' q₀ R₀ q z w hz hw hadm hR
  unfold InnerValid at hz
  obtain ⟨hqin, -, hzr, hzd⟩ := hz
  obtain ⟨hθq, hyq⟩ : θ₀ < q.re ∧ -(α₀ * q.re) < (if upper then q.im else -q.im) := hqin
  unfold InnerAdmissible at hadm
  obtain ⟨hthr, hq4, hqq₀, h4⟩ := hadm
  have hthr1 : 1 < L.geometry.threshold := L.geometry.threshold_large
  have hq0 : 0 < q₀ := by linarith
  have hq_re : 0 < q.re := by linarith [le_max_left 1 L.geometry.threshold]
  have hqpos : 0 < ‖q‖ := by linarith
  have hqne : q ≠ 0 := norm_pos_iff.1 hqpos
  have hqR : ‖q‖ < R₀ := by linarith
  have hR0 : 0 < R₀ := by linarith
  -- the charge radius and the common denominator
  have hd1 : 1 ≤ d := additiveASlowDenominator_pos S
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hr_def : r = 16 * (d : ℝ) + 32 := rfl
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
    rw [hEdef]; exact exponent_abs_le_room S j
  -- the core fraction gives `c' K ≤ 1 / 2000`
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
  -- the room radius `7/4 c' m`
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt :=
    ⟨_, rfl⟩
  have hm_pos : 0 < m := by
    rw [hmdef]
    exact lt_min (lt_min P.profileRadius_positive A.formal.fiberRadius_positive)
      L.geometry.tilt_positive
  have hm_P : m ≤ P.profileRadius := by
    rw [hmdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hm_fib : m ≤ A.formal.fiberRadius := by
    rw [hmdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hPL : 64 * P.profileRadius < L.profileRadius := by
    linarith [P.profile_inside, A.formal.profileRoom]
  have hPLp : 64 * P.parameterRadius < L.parameterRadius := by
    linarith [P.parameter_inside, A.formal.parameterRoom]
  have hρ0 : 0 ≤ 7 / 4 * (c' * m) := by
    have := mul_nonneg hc'.le hm_pos.le
    linarith
  have hrK : 7 / 4 * (c' * m) * K < m := by
    have := mul_le_mul_of_nonneg_left hcK hm_pos.le
    linarith
  -- the bounded point of the charge room
  have hw' : additiveAComplexBoundedCLM C w ∈ additiveABoundedBox S
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius)) := hw.1
  rw [← hmdef] at hw'
  set y := additiveAComplexBoundedCLM C w with hydef
  simp only [additiveABoundedBox, Set.mem_ofPred_eq] at hw'
  obtain ⟨hδ, hχ, hv, hη⟩ := hw'
  have hχj : ∀ j : Fin S.slow.count, ‖y.2.1 j‖ < 7 / 4 * (c' * m) := fun j =>
    (norm_le_pi_norm y.2.1 j).trans_lt hχ
  -- the cap or the ball bound on the ratio `‖z‖^d R₀ / ‖q‖`
  have hzM : ‖z‖ ^ d * R₀ ≤ M * ‖q‖ := by
    rcases hR with h | h
    · have h1 : ‖z‖ ^ d * R₀ ≤ ‖z‖ ^ d * (2 * R') :=
        mul_le_mul_of_nonneg_left h (by positivity)
      have h3 : 256 * ‖q‖ ≤ M * ‖q‖ := mul_le_mul_of_nonneg_right hM256 hqpos.le
      linarith
    · have h1 : ‖z‖ ^ d * R₀ ≤ ‖z‖ ^ d * (4 * ‖q‖) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      have h2 : ‖z‖ ^ d ≤ (2 * r) ^ d := pow_le_pow_left₀ (norm_nonneg z) (by linarith) d
      have h3 : ‖z‖ ^ d * (4 * ‖q‖) ≤ (2 * r) ^ d * (4 * ‖q‖) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      have h4 : 4 * (2 * r) ^ d ≤ (8 * r) ^ d := by
        have hfac : (8 * r) ^ d = 4 ^ d * (2 * r) ^ d := by
          rw [← mul_pow]; ring_nf
        have h4d : (4 : ℝ) ≤ 4 ^ d := by
          calc (4 : ℝ) = 4 ^ 1 := by norm_num
            _ ≤ 4 ^ d := pow_le_pow_right₀ (by norm_num) hd1
        rw [hfac]
        exact mul_le_mul_of_nonneg_right h4d (by positivity)
      have h5 : (4 * (2 * r) ^ d) * ‖q‖ ≤ (8 * r) ^ d * ‖q‖ :=
        mul_le_mul_of_nonneg_right h4 hqpos.le
      rw [hMdef]
      linarith
  -- polygon and inner room
  have hyabs : |(if upper then q.im else -q.im)| = |q.im| := by cases upper <;> simp
  have hpyq : q₀ ≤ q.re + |(if upper then q.im else -q.im)| := by
    have hn := Complex.norm_le_abs_re_add_abs_im q
    rw [abs_of_pos hq_re] at hn
    rw [hyabs]
    linarith
  have hob_q : L.geometry.obstacle * q₀ - L.geometry.tilt * |q.re| <
      (if upper then q.im else -q.im) := by
    rw [abs_of_pos hq_re]
    exact innerObstacle_aux L.geometry.tilt_positive L.geometry.tilt_small hα₀t
      (by linarith [L.geometry.obstacle_small]) hq_re hq0.le hpyq hyq
  have hpoly_q : q ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
      L.geometry.tilt q₀ R₀ upper :=
    mem_additivePolygon_of_norm_lt L.geometry.factor_large L.geometry.slope_large hqR hob_q
  have hnhalf : ‖q / 2‖ = ‖q‖ / 2 := by rw [norm_div]; norm_num
  have hob_half : L.geometry.obstacle * q₀ - L.geometry.tilt * |(q / 2).re| <
      (if upper then (q / 2).im else -(q / 2).im) := by
    simp only [Complex.div_ofNat_re, Complex.div_ofNat_im]
    rw [abs_of_pos (by linarith : (0 : ℝ) < q.re / 2)]
    have hA := innerObstacle_aux (c := 2 * L.geometry.obstacle) L.geometry.tilt_positive
      L.geometry.tilt_small hα₀t (by linarith [L.geometry.obstacle_small]) hq_re hq0.le hpyq hyq
    have hyh : (if upper then q.im / 2 else -(q.im / 2)) =
        (if upper then q.im else -q.im) / 2 := by
      split_ifs <;> ring
    rw [hyh]
    linarith
  have hpoly_half : q / 2 ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
      L.geometry.tilt q₀ R₀ upper :=
    mem_additivePolygon_of_norm_lt L.geometry.factor_large L.geometry.slope_large
      (by rw [hnhalf]; linarith) hob_half
  have hinner : q / 2 ∈ L.geometry.innerRoom upper q₀ R₀ := by
    unfold AdditiveLateralGeometry.innerRoom
    rw [Set.mem_ofPred_eq]
    refine ⟨hpoly_half, ?_, ?_⟩
    · rw [hnhalf]; linarith
    · rw [hnhalf]; linarith
  have hdom : q ∈ L.geometry.domain upper q₀ R₀ := by
    unfold AdditiveLateralGeometry.domain additiveExtendedPolygon
    exact Or.inl (Or.inl hpoly_q)
  -- the radial profile box
  have hLp : 0 < L.profileRadius := L.profileRadius_positive
  have hbox : ∀ i : Fin (S.slow.count + 1),
      ‖innerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension i) *
        (if 0 < additiveSlowWeight S.slow i then
          (((Real.rpow R₀ (additiveSlowWeight S.slow i : ℝ)) : ℝ) : ℂ) else 1)‖ < L.profileRadius := by
    intro i
    induction i using Fin.addCases with
    | left j =>
      have hwj : additiveSlowWeight S.slow (Fin.castAdd 1 j) = S.slow.exponent j := by
        simp [additiveSlowWeight]
      have hamp : innerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 j)) =
          y.2.1 j * (if S.slow.exponent j < 0 then
            Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log 2)
          else z ^ innerPositivePower S j *
            Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q)) := by
        simp [innerAmplitudes]
      rw [hamp, hwj]
      rcases lt_or_ge (S.slow.exponent j) 0 with he | he
      · have hF : ¬ (0 < S.slow.exponent j) := not_lt.2 he.le
        have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [if_pos he, if_neg hF, mul_one, norm_mul, norm_exp_neg_mul_log_eq (w := 2) two_ne_zero,
          h2]
        have hE2 : (2 : ℝ) ^ (-((S.slow.exponent j : ℚ) : ℝ)) ≤ K := by
          have h1 : (2 : ℝ) ^ (-((S.slow.exponent j : ℚ) : ℝ)) ≤ (2 : ℝ) ^ (E : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by linarith [neg_le_abs ((S.slow.exponent j : ℚ) : ℝ), hEb j])
          rw [Real.rpow_natCast] at h1
          have h2' : (2 : ℝ) ^ E ≤ M ^ E := pow_le_pow_left₀ (by norm_num) (by linarith) E
          rw [hKdef]
          linarith
        have hχK : ‖y.2.1 j‖ * (2 : ℝ) ^ (-((S.slow.exponent j : ℚ) : ℝ)) ≤
            7 / 4 * (c' * m) * K :=
          mul_le_mul (hχj j).le hE2 (by positivity) hρ0
        linarith [P.profileRadius_positive]
      · have hnn : ¬ (S.slow.exponent j < 0) := not_lt.2 he
        have he' : (0 : ℝ) ≤ ((S.slow.exponent j : ℚ) : ℝ) := Rat.cast_nonneg.2 he
        have hF : (if 0 < S.slow.exponent j then
              ((Real.rpow R₀ ((S.slow.exponent j : ℚ) : ℝ) : ℝ) : ℂ) else 1) =
            ((Real.rpow R₀ ((S.slow.exponent j : ℚ) : ℝ) : ℝ) : ℂ) := by
          rcases he.eq_or_lt with h0 | hpos
          · rw [← h0]; simp
          · rw [if_pos hpos]
        set A := z ^ innerPositivePower S j *
          Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q) with hA
        have hFnn : (0 : ℝ) ≤ Real.rpow R₀ ((S.slow.exponent j : ℚ) : ℝ) := Real.rpow_nonneg hR0.le _
        rw [if_neg hnn, hF, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hFnn]
        have hslot := innerSlot_norm_le (z := z) (q := q) (N := innerPositivePower S j) (d := d)
          (R := R₀) (M := M) (e := S.slow.exponent j) hqne hR0 he'
          (innerPositivePower_cast S j he) hzM
        have hMe : M ^ ((S.slow.exponent j : ℚ) : ℝ) ≤ K := by
          have hEj : ((S.slow.exponent j : ℚ) : ℝ) ≤ (E : ℝ) := (le_abs_self _).trans (hEb j)
          rw [hKdef, ← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hM1 hEj
        have hprod : ‖A‖ * Real.rpow R₀ ((S.slow.exponent j : ℚ) : ℝ) ≤ K := hslot.trans hMe
        have hmul : ‖y.2.1 j‖ * (‖A‖ * Real.rpow R₀ ((S.slow.exponent j : ℚ) : ℝ)) ≤
            7 / 4 * (c' * m) * K :=
          mul_le_mul (hχj j).le hprod (by positivity) hρ0
        rw [mul_assoc]
        linarith [P.profileRadius_positive]
    | right k =>
      obtain rfl : k = 0 := Subsingleton.elim _ _
      have hw_last : additiveSlowWeight S.slow (Fin.natAdd S.slow.count 0) = -1 := by
        simp [additiveSlowWeight]
      have hamp : innerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension
          (Fin.natAdd S.slow.count 0)) = 2 * y.1 := by
        simp [innerAmplitudes]
      rw [hamp, hw_last, if_neg (by norm_num), mul_one, norm_mul]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2]
      have hρle : 7 / 4 * (c' * m) ≤ 7 / 4 * (c' * m) * K := le_mul_of_one_le_right hρ0 hK1
      linarith [P.profileRadius_positive]
  have hprof : ‖(fun i : Fin (S.slow.count + 1) => innerAmplitudes S q z y
      (Fin.castAdd S.ordinaryDimension i) *
        (if 0 < additiveSlowWeight S.slow i then
          (((Real.rpow R₀ (additiveSlowWeight S.slow i : ℝ)) : ℝ) : ℂ) else 1))‖ < L.profileRadius :=
    (pi_norm_lt_iff hLp).2 hbox
  have hpar_eq : (fun i : Fin S.ordinaryDimension =>
      innerAmplitudes S q z y (Fin.natAdd (S.slow.count + 1) i)) = y.2.2.2 := by
    funext i
    simp [innerAmplitudes]
  have hpar : ‖(fun i : Fin S.ordinaryDimension =>
      innerAmplitudes S q z y (Fin.natAdd (S.slow.count + 1) i)) -
        complexify S.parameterCenter‖ < L.parameterRadius := by
    rw [hpar_eq]
    have hc1 : c' * P.parameterRadius ≤ P.parameterRadius :=
      mul_le_of_le_one_left P.parameterRadius_positive.le (by linarith)
    linarith [P.parameterRadius_positive]
  have hstate : ‖y.2.2.1‖ < L.stateRadius / 8 := by
    have hs1 : c' * m ≤ c' * (L.stateRadius / 2) :=
      mul_le_mul_of_nonneg_left (hm_fib.trans_lt A.formal.fiberRadius_smaller).le hc'.le
    have hs2 : c' * (L.stateRadius / 2) ≤ 1 / 2000 * (L.stateRadius / 2) :=
      mul_le_mul_of_nonneg_right hc'small (by linarith [L.stateRadius_positive])
    linarith [L.stateRadius_positive]
  have hhalf_re : 0 < (q / 2).re := by
    rw [Complex.div_ofNat_re]
    linarith
  have hbox_mem : innerAmplitudes S q z y ∈ radialProfileBox S.slow (complexify S.parameterCenter)
      L.profileRadius L.parameterRadius R₀ := by
    unfold radialProfileBox
    rw [Set.mem_ofPred_eq]
    exact ⟨hprof, hpar⟩
  have hmem : innerPoint S q z y ∈ additiveAParameterDomain L.geometry S L.profileRadius
      L.parameterRadius upper q₀ R₀ := by
    unfold additiveAParameterDomain innerPoint
    rw [Set.mem_ofPred_eq]
    exact ⟨hinner, hdom, hbox_mem⟩
  exact ⟨hmem, hq_re, hhalf_re, hqR, hstate⟩

end Hilbert16.AdditiveA
