import Hilbert16.AdditiveA.ChargeBaseDefs
import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageExistence
import Hilbert16.AdditiveA.PassageRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.FormalRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Split
import Hilbert16.AdditiveA.Pending.PrincipalLog
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.LateralFormalArguments
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.Series
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.Elimination.FormalPrimitives.Truncation
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # The normalization of the slope primitive at the anchor -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- One term of a truncated formal sum: `R⁻¹ ^ j ‖c‖ ≤ G K (1/2)^j` once `G j ≤ R/2`. -/
private lemma tail_term_le {G R K : ℝ} {j : ℕ} {c : ℂ} (hG : 0 < G) (hR : 0 < R) (hK : 0 ≤ K)
    (hj : G * (j : ℝ) ≤ R / 2) (hc : ‖c‖ ≤ G ^ (j + 1) * (j.factorial : ℝ) * K) :
    R⁻¹ ^ j * ‖c‖ ≤ G * K * (1 / 2) ^ j := by
  have hR0 : R ≠ 0 := hR.ne'
  have hfac : (j.factorial : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast Nat.factorial_le_pow j
  have hratio : G * (j : ℝ) / R ≤ 1 / 2 := by
    rw [div_le_iff₀ hR]; linarith
  have hnn : 0 ≤ G * (j : ℝ) / R := by positivity
  calc R⁻¹ ^ j * ‖c‖ ≤ R⁻¹ ^ j * (G ^ (j + 1) * (j.factorial : ℝ) * K) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ R⁻¹ ^ j * (G ^ (j + 1) * (j : ℝ) ^ j * K) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (by positivity)) hK
    _ = G * K * (G * (j : ℝ) / R) ^ j := by
        rw [div_pow, mul_pow]; ring
    _ ≤ G * K * (1 / 2) ^ j :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hratio j) (by positivity)

/-- The difference of two initial partial sums is bounded by the sum of the norms between them. -/
private lemma sum_range_sub_norm_le (f : ℕ → ℂ) (a b : ℕ) :
    ‖∑ j ∈ Finset.range a, f j - ∑ j ∈ Finset.range b, f j‖ ≤
      ∑ j ∈ Finset.Ico (min a b) (max a b), ‖f j‖ := by
  rcases le_total a b with h | h
  · have e : ∑ j ∈ Finset.range a, f j - ∑ j ∈ Finset.range b, f j =
        -∑ j ∈ Finset.Ico a b, f j := by
      rw [Finset.sum_Ico_eq_sub f h]; ring
    rw [e, norm_neg, min_eq_left h, max_eq_right h]
    exact norm_sum_le _ _
  · have e : ∑ j ∈ Finset.range a, f j - ∑ j ∈ Finset.range b, f j =
        ∑ j ∈ Finset.Ico b a, f j := by
      rw [Finset.sum_Ico_eq_sub f h]
    rw [e, min_eq_right h, max_eq_left h]
    exact norm_sum_le _ _

/-- Closed form of a geometric tail: `∑_{m ≤ j < M} (1/2)^j = 2 ((1/2)^m - (1/2)^M)`. -/
private lemma half_pow_Ico_eq (m M : ℕ) (hM : m ≤ M) :
    ∑ j ∈ Finset.Ico m M, (1 / 2 : ℝ) ^ j = 2 * ((1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ M) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [Finset.sum_Ico_succ_top hn, ih]; ring

/-- A geometric tail is at most `2 (1/2)^m`. -/
private lemma half_pow_Ico_le (m M : ℕ) (hM : m ≤ M) :
    ∑ j ∈ Finset.Ico m M, (1 / 2 : ℝ) ^ j ≤ 2 * (1 / 2 : ℝ) ^ m := by
  rw [half_pow_Ico_eq m M hM]
  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M := by positivity
  linarith

/-- A polynomial of degree below two is bounded by the sum of its two coefficient norms
times a bound `K ≥ 1` of its argument. -/
private lemma eval_norm_le_of_natDegree {p : Polynomial ℂ} {v : ℂ} {K : ℝ}
    (hdeg : p.natDegree < 2) (hv : ‖v‖ ≤ K) (hK : 1 ≤ K) :
    ‖p.eval v‖ ≤ (∑ l ∈ Finset.range 2, ‖p.coeff l‖) * K := by
  rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
  have hl2 : l < 2 := Finset.mem_range.mp hl
  rw [norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  interval_cases l <;> simp [hv, hK]

/-- The modulus of `exp(-log R)` is `R⁻¹`. -/
private lemma norm_exp_neg_log_ofReal {R : ℝ} (hR : 0 < R) :
    ‖Complex.exp (-((Real.log R : ℝ) : ℂ))‖ = R⁻¹ := by
  rw [Complex.norm_exp]
  simp [Real.exp_neg, Real.exp_log hR]

/-- The decay of the tail: `(2 log(8x) + 4) e^{-a x/2} ≤ 64/a + 2` for `x ≥ 1`. -/
private lemma log_tail_decay {a x : ℝ} (ha : 0 < a) (hx : 1 ≤ x) :
    (2 * Real.log (8 * x) + 4) * Real.exp (-(a * x / 2)) ≤ 64 / a + 2 := by
  have hx0 : 0 < x := by linarith
  have hlog : Real.log (8 * x) ≤ 8 * x - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hexp : a * x / 4 + 1 ≤ Real.exp (a * x / 4) := Real.add_one_le_exp _
  have hnn : 0 ≤ a * x / 4 := by positivity
  have hexp1 : 1 ≤ Real.exp (a * x / 4) := by linarith
  have hprod : Real.exp (a * x / 4) * Real.exp (-(a * x / 2)) = Real.exp (-(a * x / 4)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hle1 : Real.exp (-(a * x / 4)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hxe : x ≤ 4 / a * Real.exp (a * x / 4) := by
    rw [show 4 / a * Real.exp (a * x / 4) = (4 * Real.exp (a * x / 4)) / a by ring,
      le_div_iff₀ ha]
    nlinarith
  have h64 : 64 / a * Real.exp (a * x / 4) = 16 * (4 / a * Real.exp (a * x / 4)) := by ring
  have hsmall : 2 * Real.log (8 * x) + 4 ≤ (64 / a + 2) * Real.exp (a * x / 4) := by
    have h1 : 2 * Real.log (8 * x) + 4 ≤ 16 * x + 2 := by linarith
    have h2 : 16 * x ≤ 64 / a * Real.exp (a * x / 4) := by linarith
    have h3 : (64 / a + 2) * Real.exp (a * x / 4) = 64 / a * Real.exp (a * x / 4) +
        2 * Real.exp (a * x / 4) := by ring
    linarith
  have hKa : 0 < 64 / a + 2 := by have := div_pos (by norm_num : (0 : ℝ) < 64) ha; linarith
  calc (2 * Real.log (8 * x) + 4) * Real.exp (-(a * x / 2))
      ≤ (64 / a + 2) * Real.exp (a * x / 4) * Real.exp (-(a * x / 2)) :=
        mul_le_mul_of_nonneg_right hsmall (Real.exp_pos _).le
    _ = (64 / a + 2) * (Real.exp (a * x / 4) * Real.exp (-(a * x / 2))) := by ring
    _ = (64 / a + 2) * Real.exp (-(a * x / 4)) := by rw [hprod]
    _ ≤ (64 / a + 2) * 1 := mul_le_mul_of_nonneg_left hle1 hKa.le
    _ = 64 / a + 2 := mul_one _

/-- Every absolute value of a slow exponent is at most the exponent bound of the room data. -/
private lemma abs_exponent_le_room (D : AdditiveARoomData) (j : Fin D.slow.count) :
    |((D.slow.exponent j : ℚ) : ℝ)| ≤ (additiveARoomExponentBound D : ℝ) := by
  rw [additiveARoomExponentBound, Nat.cast_sum]
  exact (Nat.le_ceil _).trans (Finset.single_le_sum
    (f := fun i : Fin D.slow.count => ((⌈|((D.slow.exponent i : ℚ) : ℝ)|⌉₊ : ℕ) : ℝ))
    (fun i _ => Nat.cast_nonneg _) (Finset.mem_univ j))

/-- An exponential bounded by a power of eight. -/
private lemma exp_le_eight_pow {t : ℝ} {E : ℕ} (h : t ≤ (E : ℝ) * Real.log 8) :
    Real.exp t ≤ (8 : ℝ) ^ E := by
  calc Real.exp t ≤ Real.exp ((E : ℝ) * Real.log 8) := Real.exp_le_exp.mpr h
    _ = Real.exp (Real.log 8) ^ E := Real.exp_nat_mul _ _
    _ = (8 : ℝ) ^ E := by rw [Real.exp_log (by norm_num)]

/-- An exponential bounded by two. -/
private lemma exp_le_two {t : ℝ} (h : t ≤ Real.log 2) : Real.exp t ≤ 2 := by
  calc Real.exp t ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr h
    _ = 2 := Real.exp_log (by norm_num)

/-- The cone inequality that places the inner clock on the principal side of the lateral polygon. -/
private lemma cone_aux {tilt obstacle a b n s α : ℝ} (htilt : 0 < tilt) (htilt1 : tilt < 1)
    (hobs0 : 0 ≤ obstacle) (hobs : obstacle < tilt / 4) (ha : 3 < a) (hα : α ≤ tilt / 64)
    (hn0 : 0 ≤ n) (hn : n ≤ a + |b|) (hs : s = |b| ∨ s = -|b|) (hcone : -(α * a) < s) :
    obstacle * n - tilt * a < s := by
  have hb0 : 0 ≤ |b| := abs_nonneg b
  have ha0 : 0 < a := by linarith
  have h1 : obstacle * n ≤ tilt / 4 * (a + |b|) :=
    (mul_le_mul_of_nonneg_right hobs.le hn0).trans (mul_le_mul_of_nonneg_left hn (by linarith))
  rcases hs with hs | hs
  · subst hs
    nlinarith [mul_nonneg hb0 (by linarith : (0 : ℝ) ≤ 1 - tilt / 4), mul_pos htilt ha0]
  · subst hs
    have hαa : α * a ≤ tilt / 64 * a := mul_le_mul_of_nonneg_right hα ha0.le
    have hba : |b| < tilt / 64 * a := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hba.le (by linarith : (0 : ℝ) ≤ tilt / 4 + 1),
      mul_pos (mul_pos htilt ha0) (sub_pos.mpr htilt1), mul_pos htilt ha0]

/-- The sign of the inner imaginary part, written with the modulus. -/
private lemma side_abs (upper : Bool) (b : ℝ) :
    (if upper then b else -b) = |b| ∨ (if upper then b else -b) = -|b| := by
  rcases abs_choice b with h | h <;> cases upper <;> simp [h]

/-- The inner clock lies in the lateral polygon with the moduli `‖q‖` and `2 ‖Q‖`. -/
private lemma clock_mem_polygon (G : AdditiveLateralGeometry) (upper : Bool) (q Q : ℂ)
    {θ α : ℝ} (hθ : max 1 G.threshold + 2 ≤ θ) (hα : α ≤ G.tilt / 64) (hqθ : θ < q.re)
    (hq3 : 3 * ‖q‖ < ‖Q‖) (hcone : -(α * q.re) < if upper then q.im else -q.im) :
    q ∈ additivePolygon G.factor G.slope G.obstacle G.tilt ‖q‖ (2 * ‖Q‖) upper := by
  have hthr1 : (1 : ℝ) ≤ max 1 G.threshold := le_max_left _ _
  have hq_re : 3 < q.re := by linarith
  have hqn0 : 0 ≤ ‖q‖ := norm_nonneg q
  have hQ0 : 0 < ‖Q‖ := by linarith
  have hre_le : |q.re| ≤ ‖q‖ := Complex.abs_re_le_norm q
  have him_le : |q.im| ≤ ‖q‖ := Complex.abs_im_le_norm q
  have hn_le : ‖q‖ ≤ |q.re| + |q.im| := Complex.norm_le_abs_re_add_abs_im q
  have hre_abs : |q.re| = q.re := abs_of_pos (by linarith)
  have hfac : 8 < G.factor := G.factor_large
  have hslope : 2 < G.slope := G.slope_large
  have hobs : G.obstacle < G.tilt / 4 := G.obstacle_small
  have hobs0 : 0 < G.obstacle := G.obstacle_positive
  have htilt : 0 < G.tilt := G.tilt_positive
  have htilt1 : G.tilt < 1 := by linarith [G.tilt_small]
  have hside := side_abs upper q.im
  have h8 : 8 * (2 * ‖Q‖) ≤ G.factor * (2 * ‖Q‖) :=
    mul_le_mul_of_nonneg_right hfac.le (by linarith)
  have hpos : 0 < G.factor * (2 * ‖Q‖) := mul_pos (by linarith) (by linarith)
  have hM : ‖Q‖ ≤ G.factor * (2 * ‖Q‖) - |q.re| := by linarith
  have h2M : 2 * (G.factor * (2 * ‖Q‖) - |q.re|) ≤
      G.slope * (G.factor * (2 * ‖Q‖) - |q.re|) :=
    mul_le_mul_of_nonneg_right hslope.le (by linarith)
  simp only [additivePolygon, Set.mem_setOf_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · linarith [le_abs_self q.re]
  · linarith
  · rw [hre_abs]
    exact cone_aux htilt htilt1 hobs0.le hobs hq_re hα hqn0 (by linarith) hside hcone

/-- The real point `R` with `‖q‖ < 2R ≤ 16 ‖Q‖` lies in the lateral polygon with moduli `‖q‖`, `2 ‖Q‖`. -/
private lemma radial_mem_polygon (G : AdditiveLateralGeometry) (upper : Bool) (q Q : ℂ) {R : ℝ}
    (hQ0 : 0 < ‖Q‖) (hR0 : 0 < R) (hR8 : R ≤ 8 * ‖Q‖) (hqR : ‖q‖ < 2 * R) :
    ((R : ℝ) : ℂ) ∈ additivePolygon G.factor G.slope G.obstacle G.tilt ‖q‖ (2 * ‖Q‖) upper := by
  have hfac : 8 < G.factor := G.factor_large
  have hslope : 2 < G.slope := G.slope_large
  have hobs : G.obstacle < G.tilt / 4 := G.obstacle_small
  have hobs0 : 0 < G.obstacle := G.obstacle_positive
  have htilt : 0 < G.tilt := G.tilt_positive
  have h8 : 8 * (2 * ‖Q‖) ≤ G.factor * (2 * ‖Q‖) :=
    mul_le_mul_of_nonneg_right hfac.le (by linarith)
  have hpos : 0 < G.factor * (2 * ‖Q‖) := mul_pos (by linarith) (by linarith)
  have hM : 0 < G.factor * (2 * ‖Q‖) - R := by linarith
  simp only [additivePolygon, Set.mem_setOf_eq, Complex.ofReal_re, Complex.ofReal_im,
    abs_of_pos hR0, abs_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · linarith
  · exact mul_pos (by linarith) hM
  · have h1 := mul_lt_mul_of_pos_left hqR hobs0
    have h2 := mul_lt_mul_of_pos_right hobs (by linarith : (0 : ℝ) < 2 * R)
    have h3 := mul_pos htilt hR0
    split_ifs <;> nlinarith

/-- A complex integer power of a rational exponent cast: the last slot of a finite append. -/
private lemma fin_append_last {α : Type*} {m : ℕ} (u : Fin m → α) (v : Fin 1 → α) :
    Fin.append u v (Fin.last m) = v 0 := by
  have h : Fin.last m = Fin.natAdd m (0 : Fin 1) := rfl
  rw [h, Fin.append_right]

private lemma passageParameters_clock (S : AdditiveASpec) (Q δ : ℂ)
    (χ : ComplexSpace S.slow.count) (η : ComplexSpace S.ordinaryDimension) :
    passageParameters S Q δ χ η (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = δ := by
  unfold passageParameters
  rw [Fin.append_left, fin_append_last]

private lemma passageParameters_slow (S : AdditiveASpec) (Q δ : ℂ)
    (χ : ComplexSpace S.slow.count) (η : ComplexSpace S.ordinaryDimension)
    (j : Fin S.slow.count) :
    passageParameters S Q δ χ η (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) =
      χ j * (if S.slow.exponent j < 0 then 1 else
        Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log Q)) := by
  unfold passageParameters
  rw [Fin.append_left]
  exact Fin.append_left _ _ j

private lemma passageParameters_natAdd (S : AdditiveASpec) (Q δ : ℂ)
    (χ : ComplexSpace S.slow.count) (η : ComplexSpace S.ordinaryDimension)
    (i : Fin S.ordinaryDimension) :
    passageParameters S Q δ χ η (Fin.natAdd (S.slow.count + 1) i) = η i := by
  unfold passageParameters
  exact Fin.append_right _ _ i

private lemma principal_natAdd (S : AdditiveASpec) (q w : ℂ)
    (X : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) (i : Fin S.ordinaryDimension) :
    principalFormalArguments S q w X (Fin.natAdd (S.slow.count + 1) i) =
      X (Fin.natAdd (S.slow.count + 1) i) := by
  unfold principalFormalArguments
  exact Fin.append_right _ _ i

private lemma additiveSlowWeight_last (S : SlowProfileList) :
    additiveSlowWeight S (Fin.last S.count) = -1 := by
  unfold additiveSlowWeight
  exact fin_append_last _ _

private lemma additiveSlowWeight_castSucc (S : SlowProfileList) (j : Fin S.count) :
    additiveSlowWeight S (Fin.castSucc j) = S.exponent j := by
  unfold additiveSlowWeight
  exact Fin.append_left _ _ j

/-- A slow component of the principal formal arguments has modulus at most `8^E` times the
amplitude, when the exponent is at most `E` in absolute value. -/
private lemma slow_factor_norm {e : ℚ} {c Q q : ℂ} {R : ℝ} {E : ℕ}
    (hR : 0 < R) (hQ : 0 < ‖Q‖) (hQR2 : R ≤ 8 * ‖Q‖) (hq : 0 < ‖q‖) (hqR : ‖q‖ < 2 * R)
    (he : |(e : ℝ)| ≤ (E : ℝ)) :
    ‖c * (if e < 0 then 1 else Complex.exp (-(e : ℂ) * Complex.log Q)) *
        Complex.exp ((e : ℂ) * (if 0 < e then Complex.log (R : ℂ) else
          Complex.log (R : ℂ) - Complex.log q))‖ ≤ (8 : ℝ) ^ E * ‖c‖ := by
  rcases lt_trichotomy e 0 with he0 | he0 | he0
  · rw [if_pos he0, if_neg (not_lt.mpr he0.le), mul_one, norm_mul, Complex.norm_exp]
    have hre : ((e : ℂ) * (Complex.log (R : ℂ) - Complex.log q)).re =
        (e : ℝ) * (Real.log R - Real.log ‖q‖) := by
      simp [Complex.log_re, Complex.norm_real, Real.norm_of_nonneg hR.le]
    rw [hre]
    refine (mul_le_mul_of_nonneg_left (exp_le_eight_pow ?_) (norm_nonneg c)).trans_eq
      (mul_comm _ _)
    have hs : -Real.log 2 ≤ Real.log R - Real.log ‖q‖ := by
      have h1 : Real.log ‖q‖ - Real.log R ≤ Real.log 2 := by
        have h2 : Real.log (‖q‖ / R) = Real.log ‖q‖ - Real.log R :=
          Real.log_div hq.ne' hR.ne'
        rw [← h2]
        exact Real.log_le_log (div_pos hq hR) (by rw [div_le_iff₀ hR]; linarith)
      linarith
    have he' : -(e : ℝ) ≤ (E : ℝ) := by linarith [neg_le_abs (e : ℝ)]
    calc (e : ℝ) * (Real.log R - Real.log ‖q‖) ≤ (e : ℝ) * (-Real.log 2) :=
          mul_le_mul_of_nonpos_left hs (by exact_mod_cast he0.le)
      _ = (-(e : ℝ)) * Real.log 2 := by ring
      _ ≤ (E : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_right he' (Real.log_nonneg (by norm_num))
      _ ≤ (E : ℝ) * Real.log 8 :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by norm_num))
            (Nat.cast_nonneg _)
  · have hL : ‖c * (if e < 0 then 1 else Complex.exp (-(e : ℂ) * Complex.log Q)) *
        Complex.exp ((e : ℂ) * (if 0 < e then Complex.log (R : ℂ) else
          Complex.log (R : ℂ) - Complex.log q))‖ = ‖c‖ := by
      rw [he0]
      simp
    rw [hL]
    exact le_mul_of_one_le_left (norm_nonneg c) (one_le_pow₀ (by norm_num))
  · rw [if_neg (not_lt.mpr he0.le), if_pos he0, mul_assoc, ← Complex.exp_add, norm_mul,
      Complex.norm_exp]
    have hre : (-(e : ℂ) * Complex.log Q + (e : ℂ) * Complex.log (R : ℂ)).re =
        (e : ℝ) * (Real.log R - Real.log ‖Q‖) := by
      simp [Complex.log_re, Complex.norm_real, Real.norm_of_nonneg hR.le] <;> ring
    rw [hre]
    refine (mul_le_mul_of_nonneg_left (exp_le_eight_pow ?_) (norm_nonneg c)).trans_eq
      (mul_comm _ _)
    have hdiff : Real.log R - Real.log ‖Q‖ ≤ Real.log 8 := by
      have h1 : Real.log R - Real.log ‖Q‖ = Real.log (R / ‖Q‖) :=
        (Real.log_div hR.ne' hQ.ne').symm
      rw [h1]
      exact Real.log_le_log (div_pos hR hQ) (by rw [div_le_iff₀ hQ]; linarith)
    have he0' : (0 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he0.le
    calc (e : ℝ) * (Real.log R - Real.log ‖Q‖) ≤ (e : ℝ) * Real.log 8 :=
          mul_le_mul_of_nonneg_left hdiff he0'
      _ ≤ (E : ℝ) * Real.log 8 :=
          mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) he) (Real.log_nonneg (by norm_num))

/-- The clock component of the principal formal arguments has modulus at most twice its amplitude. -/
private lemma clock_factor_norm {c q : ℂ} {R : ℝ} (hR : 0 < R) (hq : 0 < ‖q‖)
    (hqR : ‖q‖ < 2 * R) :
    ‖c * Complex.exp (((-1 : ℚ) : ℂ) * (Complex.log (R : ℂ) - Complex.log q))‖ ≤ 2 * ‖c‖ := by
  rw [norm_mul, Complex.norm_exp]
  have hre : (((-1 : ℚ) : ℂ) * (Complex.log (R : ℂ) - Complex.log q)).re =
      Real.log ‖q‖ - Real.log R := by
    simp [Complex.log_re, Complex.norm_real, Real.norm_of_nonneg hR.le] <;> ring
  rw [hre]
  have hexp : Real.exp (Real.log ‖q‖ - Real.log R) ≤ 2 := by
    apply exp_le_two
    have h2 : Real.log (‖q‖ / R) = Real.log ‖q‖ - Real.log R :=
      Real.log_div hq.ne' hR.ne'
    rw [← h2]
    exact Real.log_le_log (div_pos hq hR) (by rw [div_le_iff₀ hR]; linarith)
  calc ‖c‖ * Real.exp (Real.log ‖q‖ - Real.log R) ≤ ‖c‖ * 2 :=
        mul_le_mul_of_nonneg_left hexp (norm_nonneg c)
    _ = 2 * ‖c‖ := mul_comm _ _

/-- Every profile component of the principal formal arguments at the outer anchor is at most
`2 · 8^E · r` when the amplitudes are at most `r`. -/
private lemma principal_profile_le (S : AdditiveASpec) {Q q : ℂ} {R r : ℝ} {E : ℕ}
    (hR : 0 < R) (hQ : 0 < ‖Q‖) (hQR2 : R ≤ 8 * ‖Q‖) (hq : 0 < ‖q‖) (hqR : ‖q‖ < 2 * R)
    (hE : ∀ j : Fin S.slow.count, |((S.slow.exponent j : ℚ) : ℝ)| ≤ (E : ℝ))
    (hr : 0 ≤ r) {δ : ℂ} {χ : ComplexSpace S.slow.count} (hχ : ‖χ‖ ≤ r) (hδ : ‖δ‖ ≤ r)
    {η : ComplexSpace S.ordinaryDimension} (i : Fin (S.slow.count + 1)) :
    ‖principalFormalArguments S q (R : ℂ) (passageParameters S Q δ χ η)
      (Fin.castAdd S.ordinaryDimension i)‖ ≤ 2 * (8 : ℝ) ^ E * r := by
  have hE1 : (1 : ℝ) ≤ (8 : ℝ) ^ E := one_le_pow₀ (by norm_num)
  have hE0 : (0 : ℝ) ≤ (8 : ℝ) ^ E := by positivity
  unfold principalFormalArguments
  rw [Fin.append_left]
  induction i using Fin.lastCases with
  | last =>
    rw [passageParameters_clock, additiveSlowWeight_last,
      if_neg (show ¬ ((0 : ℚ) < -1) by norm_num)]
    have h := clock_factor_norm (c := δ) hR hq hqR
    calc _ ≤ 2 * ‖δ‖ := h
      _ ≤ 2 * r := by linarith
      _ ≤ 2 * (8 : ℝ) ^ E * r := by nlinarith [mul_nonneg (sub_nonneg.mpr hE1) hr]
  | cast j =>
    rw [passageParameters_slow, additiveSlowWeight_castSucc]
    have h := slow_factor_norm (c := χ j) (e := S.slow.exponent j) hR hQ hQR2 hq hqR (hE j)
    have hχj : ‖χ j‖ ≤ r := le_trans (norm_le_pi_norm χ j) hχ
    calc _ ≤ (8 : ℝ) ^ E * ‖χ j‖ := h
      _ ≤ (8 : ℝ) ^ E * r := mul_le_mul_of_nonneg_left hχj hE0
      _ ≤ 2 * (8 : ℝ) ^ E * r := by nlinarith [mul_nonneg hE0 hr]

/-- The lateral formal arguments at the outer point equal the principal ones, once the lateral
logarithms at `R` and `q` are the principal logarithms. -/
private lemma lateral_formal_eq_principal (S : AdditiveASpec) (G : AdditiveLateralGeometry)
    (upper : Bool) (q Q : ℂ) (R : ℝ)
    (X : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
    (hlogR : G.logarithm upper ‖q‖ (2 * ‖Q‖) (R : ℂ) = Complex.log (R : ℂ))
    (hlogq : G.logarithm upper ‖q‖ (2 * ‖Q‖) q = Complex.log q) :
    lateralFormalArguments G S upper ‖q‖ (2 * ‖Q‖) (q, (R : ℂ), X) =
      principalFormalArguments S q (R : ℂ) X := by
  unfold lateralFormalArguments principalFormalArguments lateralSlowProfiles
  congr 1 <;> funext i <;> simp only [hlogR, hlogq]

/-- The zero-degree slope word has a trivial power of the outer clock. -/
private lemma slowWordDegree_zero_word (d : Fin 1 → ℚ) (hd : d 0 = 0) :
    slowWordDegree d 0 1 = 0 := by
  unfold slowWordDegree
  simp [Fin.sum_univ_one, hd]

/-- The truncation of the slope word of length one, as a sum of its terms. -/
private lemma truncation_zero_one_eq {S : SlowProfileList} {p : ℕ}
    {A : AdditiveSlowSeries S p 1} (B : FormalSlowPrimitives A)
    (hdeg : slowWordDegree A.degree 0 1 = 0) (J : ℕ) (x : ComplexSpace (S.count + 1 + p))
    (logW logQ : ℂ) :
    B.truncation 0 1 J x logW logQ =
      ∑ j ∈ Finset.range J, Complex.exp (-logW) ^ j * (B.polynomial 0 1 j x).eval (logW - logQ) := by
  unfold FormalSlowPrimitives.truncation
  rw [hdeg]
  simp

/-- The fraction of the slow core is at most `1/2000` and, with the power of eight, at most `1/2000`. -/
private lemma core_fraction_bounds (D : AdditiveARoomData) :
    0 ≤ additiveAChargeCoreFraction D ∧ additiveAChargeCoreFraction D ≤ 1 / 2000 ∧
      additiveAChargeCoreFraction D * (8 : ℝ) ^ additiveARoomExponentBound D ≤ 1 / 2000 := by
  have hf0 : 0 ≤ additiveAChargeFraction D := (passageFraction_pos D).le
  have hf1 : additiveAChargeFraction D ≤ 1 / 2000 := by
    unfold additiveAChargeFraction passageFraction
    exact min_le_left _ _
  have hd : 0 < additiveARoomDenominator D :=
    Finset.prod_pos (fun j _ => (D.slow.exponent j).pos)
  have hE : additiveARoomExponentBound D ≤
      additiveARoomDenominator D * (1 + additiveARoomExponentBound D) := by
    first
      | exact (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ hd)
      | nlinarith
  have hr : (1 : ℝ) ≤ 8 * additiveAChargeRadius (additiveARoomDenominator D) := by
    unfold additiveAChargeRadius
    have : (0 : ℝ) ≤ (additiveARoomDenominator D : ℝ) := Nat.cast_nonneg _
    linarith
  have hr8 : (8 : ℝ) ≤ 8 * additiveAChargeRadius (additiveARoomDenominator D) := by
    have h1 : (1 : ℝ) ≤ additiveAChargeRadius (additiveARoomDenominator D) := by
      unfold additiveAChargeRadius
      have : (0 : ℝ) ≤ (additiveARoomDenominator D : ℝ) := Nat.cast_nonneg _
      linarith
    linarith
  have hX1 : (8 : ℝ) ^ additiveARoomExponentBound D ≤
      (8 * additiveAChargeRadius (additiveARoomDenominator D)) ^
        (additiveARoomDenominator D * (1 + additiveARoomExponentBound D)) :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) hE).trans
      (pow_le_pow_left₀ (by norm_num) hr8 _)
  have hXpos : 0 < (8 * additiveAChargeRadius (additiveARoomDenominator D)) ^
      (additiveARoomDenominator D * (1 + additiveARoomExponentBound D)) :=
    pow_pos (by linarith) _
  have hX1' : (1 : ℝ) ≤ (8 * additiveAChargeRadius (additiveARoomDenominator D)) ^
      (additiveARoomDenominator D * (1 + additiveARoomExponentBound D)) :=
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 8)).trans hX1
  unfold additiveAChargeCoreFraction
  refine ⟨div_nonneg hf0 hXpos.le, (div_le_self hf0 hX1').trans hf1, ?_⟩
  have key : additiveAChargeFraction D / (8 * additiveAChargeRadius (additiveARoomDenominator D)) ^
      (additiveARoomDenominator D * (1 + additiveARoomExponentBound D)) *
        (8 : ℝ) ^ additiveARoomExponentBound D ≤ additiveAChargeFraction D := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hXpos]
    exact mul_le_mul_of_nonneg_left hX1 hf0
  exact key.trans hf1

/-- The logarithm of the outer point minus the logarithm of the inner clock is bounded by a
logarithmic quantity in the outer clock. -/
private lemma log_diff_le {R x : ℝ} {q : ℂ} (hx : 1 ≤ x) (hR : x / 8 ≤ R) (hR8 : R ≤ 8 * x)
    (hq3 : 3 < ‖q‖) (hqx : ‖q‖ ≤ x) :
    ‖((Real.log R : ℝ) : ℂ) - Complex.log q‖ ≤ 2 * Real.log (8 * x) + 4 := by
  have hx0 : 0 < x := by linarith
  have hR0 : 0 < R := lt_of_lt_of_le (div_pos hx0 (by norm_num)) hR
  have hlog8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have h8x : Real.log (8 * x) = Real.log 8 + Real.log x := Real.log_mul (by norm_num) hx0.ne'
  have hRup : Real.log R ≤ Real.log (8 * x) := Real.log_le_log hR0 hR8
  have hRlow : -Real.log (8 * x) ≤ Real.log R := by
    have h1 : Real.log (x / 8) ≤ Real.log R := Real.log_le_log (div_pos hx0 (by norm_num)) hR
    have h2 : Real.log (x / 8) = Real.log x - Real.log 8 := Real.log_div hx0.ne' (by norm_num)
    linarith
  have hlogR : |Real.log R| ≤ Real.log (8 * x) := abs_le.mpr ⟨hRlow, hRup⟩
  have hq0 : 0 < ‖q‖ := by linarith
  have hlogq0 : 0 ≤ Real.log ‖q‖ := Real.log_nonneg (by linarith)
  have hlogq1 : Real.log ‖q‖ ≤ Real.log (8 * x) :=
    Real.log_le_log hq0 (by linarith)
  have hqarg : ‖Complex.log q‖ ≤ Real.log ‖q‖ + Real.pi := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (Complex.log q)
    rw [Complex.log_re, Complex.log_im, abs_of_nonneg hlogq0] at h1
    have h2 := Complex.abs_arg_le_pi q
    linarith
  have hnorm : ‖((Real.log R : ℝ) : ℂ)‖ = |Real.log R| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hpi := Real.pi_le_four
  calc ‖((Real.log R : ℝ) : ℂ) - Complex.log q‖
      ≤ ‖((Real.log R : ℝ) : ℂ)‖ + ‖Complex.log q‖ := norm_sub_le _ _
    _ ≤ Real.log (8 * x) + (Real.log (8 * x) + 4) := by rw [hnorm]; linarith
    _ = 2 * Real.log (8 * x) + 4 := by ring

/-- The normalization of the slow primitive at the anchor is the truncated formal slope primitive at the anchor (lateral
formal arguments and logarithms at the moduli `‖q‖, 2 ‖Q‖`) at every order `J` in the window, up to `e^{-c ‖Q‖}`.
Proof sketch: at the real point `R > 0` and at `q` the lateral logarithms are principal (`lateral_logarithm_eq_log`; `R` and `q` in
the polygon on its principal side, as in `slopeSegment_geometry`), so the lateral formal arguments at `R` are
`principalFormalArguments S q R a` and `slowChargeNormalization P ε R q a` is the same truncation at order `J_R := max 1 ⌊ε R⌋`.
The difference of the two truncations is `∑_{j}` between `min J J_R` and `max J J_R` of `R^{-j} (B_j X).eval (log R - log q)`,
with `∑_l ‖coeff l‖ ≤ G^{j+1} j!` (`FormalSlowPrimitives.gevrey`, `X` in the room as in `slopeSegment_geometry`) and
`|log R - log q| ≤ 2 log (8 ‖Q‖) + 4`. For `ε ≤ 1/(2G)` and `p ≤ 1/(16G)` each term is `≤ G 2^{-j} (…)` (`j! ≤ j^j`,
`j ≤ R/(2G)`), and `min J J_R ≥ min (p ‖Q‖ / 2) (ε ‖Q‖ / 16)` for `‖Q‖` large. Source: `06-additive.tex:813–826,889–896`. -/
theorem slopeNormalization_tail {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {θ₀ s₀ α₀ κ : ℝ}
    (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) (hs₀ : 1 ≤ s₀) (hα₀ : 0 < α₀)
    (hα₀t : α₀ ≤ L.geometry.tilt / 64) (hκ : 0 < κ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) (upper : Bool) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ T decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T < ‖Q‖ →
        ∀ w ∈ additiveAChargeRoom C κ
          (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
          (7 / 4 * (c' * P.parameterRadius)), ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
        ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
          ‖slowChargeNormalization P ε R q
                (passageParameters S Q (additiveAComplexBoundedCLM C w).1 (additiveAComplexBoundedCLM C w).2.1 (additiveAComplexBoundedCLM C w).2.2.2) -
              (P.formal 1 (fun _ => .slope) (fun _ => 0)).truncation 0 1 J
                (lateralFormalArguments L.geometry S upper ‖q‖ (2 * ‖Q‖) (passagePoint S (q, Q, (additiveAComplexBoundedCLM C w)) (R : ℂ)))
                (L.geometry.logarithm upper ‖q‖ (2 * ‖Q‖) (R : ℂ))
                (L.geometry.logarithm upper ‖q‖ (2 * ‖Q‖) q)‖ ≤
            constant * Real.exp (-(decay * ‖Q‖)) := by
  set B := P.formal 1 (fun _ => AdditiveASlowEntry.slope) (fun _ => 0) with hB
  have hG : 0 < B.constant := B.constant_positive
  have hBprof : 8 * P.profileRadius ≤ B.profileRadius := P.formal_profile 1 _ _
  have hBpar : 8 * P.parameterRadius ≤ B.parameterRadius := P.formal_parameter 1 _ _
  have hBpos : 0 < B.profileRadius := B.profileRadius_positive
  have hPprof : 0 < P.profileRadius := P.profileRadius_positive
  have hPpar : 0 < P.parameterRadius := P.parameterRadius_positive
  obtain ⟨-, hcore1, hcoreE⟩ := core_fraction_bounds (additiveARoomData S)
  have hc'1 : c' ≤ 1 / 2000 := hcc.trans hcore1
  have hc'E : c' * (8 : ℝ) ^ additiveARoomExponentBound (additiveARoomData S) ≤ 1 / 2000 :=
    (mul_le_mul_of_nonneg_right hcc (by positivity)).trans hcoreE
  set m : ℝ := min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt with hm
  have hm0 : 0 < m :=
    lt_min (lt_min hPprof A.formal.fiberRadius_positive) L.geometry.tilt_positive
  have hmP : m ≤ P.profileRadius := (min_le_left _ _).trans (min_le_left _ _)
  have hr0 : 0 ≤ 7 / 4 * (c' * m) := by
    have := mul_pos hc' hm0
    linarith
  set E := additiveARoomExponentBound (additiveARoomData S) with hE
  have hE_bound : ∀ j : Fin S.slow.count, |((S.slow.exponent j : ℚ) : ℝ)| ≤ (E : ℝ) :=
    fun j => abs_exponent_le_room (additiveARoomData S) j
  refine ⟨1 / (2 * B.constant), div_pos one_pos (mul_pos two_pos hG), fun ε hε hεle => ?_⟩
  refine ⟨1 / (16 * B.constant), div_pos one_pos (mul_pos (by norm_num) hG),
    fun p hp hpp => ?_⟩
  set c₁ : ℝ := min (p / 2) (ε / 8) with hc₁
  have hc₁pos : 0 < c₁ := lt_min (half_pos hp) (div_pos hε (by norm_num))
  set aa : ℝ := Real.log 2 * c₁ with haa
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have haa_pos : 0 < aa := mul_pos hlog2 hc₁pos
  have hKaa : 0 < 64 / aa + 2 := by
    have := div_pos (by norm_num : (0 : ℝ) < 64) haa_pos
    linarith
  refine ⟨1, aa / 2, 4 * B.constant * (64 / aa + 2), div_pos haa_pos two_pos,
    mul_pos (mul_pos (by norm_num) hG) hKaa, ?_⟩
  intro q Q hroom hTQ w hw R hQR1 hQR2 hqR J hJ1 hJ2
  set Y := additiveAComplexBoundedCLM C w with hY
  have hQ0 : 0 < ‖Q‖ := by linarith
  have hx1 : 1 ≤ ‖Q‖ := hTQ.le
  simp only [additiveWideClockRoom, Set.mem_setOf_eq] at hroom
  obtain ⟨hqθ, hq3, -, hcone, -⟩ := hroom
  have hθ1 : (1 : ℝ) ≤ max 1 L.geometry.threshold := le_max_left _ _
  have hqre3 : 3 < q.re := by linarith
  have hqn3 : 3 < ‖q‖ := lt_of_lt_of_le hqre3 (Complex.re_le_norm q)
  have hthr : L.geometry.threshold < ‖q‖ := by
    linarith [le_max_right 1 L.geometry.threshold, Complex.re_le_norm q]
  have hR0 : 0 < R := by linarith
  have hR8 : R ≤ 8 * ‖Q‖ := by linarith
  have hRq : ‖Q‖ ≤ 8 * R := by linarith
  have hx_lo : ‖Q‖ / 8 ≤ R := by linarith
  have hqxle : ‖q‖ ≤ ‖Q‖ := by linarith
  have h4q : 4 * ‖q‖ < 2 * ‖Q‖ := by linarith
  have hqpoly := clock_mem_polygon L.geometry upper q Q hθ₀ hα₀t hqθ hq3 hcone
  have hRpoly := radial_mem_polygon L.geometry upper q Q hQ0 hR0 hR8 hqR
  have hlogR := lateral_logarithm_eq_log L.geometry upper hthr h4q hRpoly
    (Or.inl (by simpa using hR0))
  have hlogq := lateral_logarithm_eq_log L.geometry upper hthr h4q hqpoly
    (Or.inl (by linarith))
  simp only [additiveAChargeRoom, additiveABoundedBox, Set.mem_setOf_eq] at hw
  rw [← hY] at hw
  obtain ⟨⟨hδ', hχ', -, hη'⟩, -⟩ := hw
  have hlat : lateralFormalArguments L.geometry S upper ‖q‖ (2 * ‖Q‖)
      (passagePoint S (q, Q, Y) (R : ℂ)) =
      principalFormalArguments S q (R : ℂ) (passageParameters S Q Y.1 Y.2.1 Y.2.2.2) :=
    lateral_formal_eq_principal S L.geometry upper q Q R _ hlogR hlogq
  rw [hlat, hlogR, hlogq]
  unfold slowChargeNormalization
  rw [← Complex.ofReal_log hR0.le]
  set x₀ := principalFormalArguments S q (R : ℂ) (passageParameters S Q Y.1 Y.2.1 Y.2.2.2)
    with hx₀
  rw [truncation_zero_one_eq B (slowWordDegree_zero_word _ rfl),
    truncation_zero_one_eq B (slowWordDegree_zero_word _ rfl)]
  -- profile and parameter bounds for the Gevrey estimate
  have hprof_pt : ∀ i : Fin (S.slow.count + 1),
      ‖x₀ (Fin.castAdd S.ordinaryDimension i)‖ < B.profileRadius := by
    intro i
    have h : ‖x₀ (Fin.castAdd S.ordinaryDimension i)‖ ≤ 2 * (8 : ℝ) ^ E * (7 / 4 * (c' * m)) :=
      principal_profile_le S hR0 hQ0 hR8 (by linarith) hqR hE_bound hr0 hχ'.le hδ'.le
        (η := Y.2.2.2) i
    have hbd : 2 * (8 : ℝ) ^ E * (7 / 4 * (c' * m)) ≤ 7 / 2 * (1 / 2000) * P.profileRadius := by
      calc 2 * (8 : ℝ) ^ E * (7 / 4 * (c' * m)) = 7 / 2 * (c' * (8 : ℝ) ^ E) * m := by ring
        _ ≤ 7 / 2 * (1 / 2000) * m :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc'E (by norm_num)) hm0.le
        _ ≤ 7 / 2 * (1 / 2000) * P.profileRadius :=
            mul_le_mul_of_nonneg_left hmP (by norm_num)
    linarith
  have hprof : ‖fun i : Fin (S.slow.count + 1) => x₀ (Fin.castAdd S.ordinaryDimension i)‖ <
      B.profileRadius := (pi_norm_lt_iff hBpos).mpr hprof_pt
  have hfun : (fun i : Fin S.ordinaryDimension => x₀ (Fin.natAdd (S.slow.count + 1) i)) = Y.2.2.2 := by
    funext i
    rw [hx₀, principal_natAdd, passageParameters_natAdd]
  have hpar : ‖(fun i : Fin S.ordinaryDimension => x₀ (Fin.natAdd (S.slow.count + 1) i)) -
      complexify S.parameterCenter‖ < B.parameterRadius := by
    rw [hfun]
    have h7 : 7 / 4 * (c' * P.parameterRadius) ≤ 8 * P.parameterRadius := by
      have := mul_le_mul_of_nonneg_right hc'1 hPpar.le
      linarith
    linarith
  have hgev : ∀ j : ℕ, ∑ l ∈ Finset.range 2, ‖(B.polynomial 0 1 j x₀).coeff l‖ ≤
      B.constant ^ (j + 1) * (j.factorial : ℝ) := by
    intro j
    have h := B.gevrey 0 1 j x₀ (Nat.zero_le 1) le_rfl hprof hpar
    simpa using h
  have hdp : ∀ j : ℕ, (B.polynomial 0 1 j x₀).natDegree < 2 := by
    intro j
    have h := B.log_degree 0 1 j x₀ (Nat.zero_le 1) le_rfl hprof hpar
    omega
  -- logarithmic bound on the exponent difference
  have hKb : ‖((Real.log R : ℝ) : ℂ) - Complex.log q‖ ≤ 2 * Real.log (8 * ‖Q‖) + 4 :=
    log_diff_le hx1 hx_lo hR8 hqn3 hqxle
  have hKone : 1 ≤ 2 * Real.log (8 * ‖Q‖) + 4 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 8 * ‖Q‖ by linarith)
    linarith
  have hKnn : 0 ≤ 2 * Real.log (8 * ‖Q‖) + 4 := by linarith
  have hKG : 0 ≤ B.constant * (2 * Real.log (8 * ‖Q‖) + 4) := mul_nonneg hG.le hKnn
  have hp16 : p * (16 * B.constant) ≤ 1 := (le_div_iff₀ (mul_pos (by norm_num) hG)).mp hpp
  have h2G : ε * (2 * B.constant) ≤ 1 := (le_div_iff₀ (mul_pos two_pos hG)).mp hεle
  -- termwise bound on the difference of the two truncations
  have hterm : ∀ j ∈ Finset.Ico (min (max 1 ⌊ε * R⌋₊) J) (max (max 1 ⌊ε * R⌋₊) J),
      ‖Complex.exp (-((Real.log R : ℝ) : ℂ)) ^ j *
          (B.polynomial 0 1 j x₀).eval (((Real.log R : ℝ) : ℂ) - Complex.log q)‖ ≤
        B.constant * (2 * Real.log (8 * ‖Q‖) + 4) * (1 / 2) ^ j := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hGj : B.constant * (j : ℝ) ≤ R / 2 := by
      rcases lt_max_iff.mp hj.2 with h | h
      · have hle : (j : ℝ) ≤ ε * R := by
          rcases Nat.eq_zero_or_pos j with h0 | h0
          · subst h0
            simp only [Nat.cast_zero]
            exact (mul_pos hε hR0).le
          · have hjf : j < ⌊ε * R⌋₊ := by
              rcases lt_max_iff.mp h with h1 | h1
              · omega
              · exact h1
            exact (Nat.cast_lt.mpr hjf).le.trans (Nat.floor_le (mul_pos hε hR0).le)
        calc B.constant * (j : ℝ) ≤ B.constant * (ε * R) :=
              mul_le_mul_of_nonneg_left hle hG.le
          _ = (ε * (2 * B.constant)) * (R / 2) := by ring
          _ ≤ 1 * (R / 2) := mul_le_mul_of_nonneg_right h2G (by linarith)
          _ = R / 2 := one_mul _
      · have hJj : (j : ℝ) ≤ 8 * p * R := by
          have hjJ : (j : ℝ) < J := by exact_mod_cast h
          calc (j : ℝ) ≤ (J : ℝ) := hjJ.le
            _ ≤ p * ‖Q‖ := hJ2
            _ ≤ p * (8 * R) := mul_le_mul_of_nonneg_left hRq hp.le
            _ = 8 * p * R := by ring
        calc B.constant * (j : ℝ) ≤ B.constant * (8 * p * R) :=
              mul_le_mul_of_nonneg_left hJj hG.le
          _ = (p * (16 * B.constant)) * (R / 2) := by ring
          _ ≤ 1 * (R / 2) := mul_le_mul_of_nonneg_right hp16 (by linarith)
          _ = R / 2 := one_mul _
    have hev := eval_norm_le_of_natDegree (hdp j) hKb hKone
    have hc : ‖(B.polynomial 0 1 j x₀).eval (((Real.log R : ℝ) : ℂ) - Complex.log q)‖ ≤
        B.constant ^ (j + 1) * (j.factorial : ℝ) * (2 * Real.log (8 * ‖Q‖) + 4) :=
      hev.trans (mul_le_mul_of_nonneg_right (hgev j) hKnn)
    rw [norm_mul, norm_pow, norm_exp_neg_log_ofReal hR0]
    exact tail_term_le hG hR0 hKnn hGj hc
  -- the minimal index is large
  have hm_lower : c₁ * ‖Q‖ - 1 ≤ ((min (max 1 ⌊ε * R⌋₊) J : ℕ) : ℝ) := by
    rw [Nat.cast_min]
    refine le_min ?_ ?_
    · have h1 : ε * R < (⌊ε * R⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (ε * R)
      have h2 : (⌊ε * R⌋₊ : ℝ) ≤ ((max 1 ⌊ε * R⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast le_max_right 1 ⌊ε * R⌋₊
      have h3 : c₁ ≤ ε / 8 := min_le_right _ _
      have h4 : c₁ * ‖Q‖ ≤ ε / 8 * ‖Q‖ := mul_le_mul_of_nonneg_right h3 hQ0.le
      have h5 : ε * (‖Q‖ / 8) ≤ ε * R := mul_le_mul_of_nonneg_left hx_lo hε.le
      linarith
    · have h3 : c₁ ≤ p / 2 := min_le_left _ _
      have h4 : c₁ * ‖Q‖ ≤ p / 2 * ‖Q‖ := mul_le_mul_of_nonneg_right h3 hQ0.le
      linarith
  -- the geometric factor
  have hpow : (1 / 2 : ℝ) ^ (min (max 1 ⌊ε * R⌋₊) J) ≤ 2 * Real.exp (-(aa * ‖Q‖)) := by
    set mm := min (max 1 ⌊ε * R⌋₊) J with hmm
    have e1 : Real.exp ((mm : ℝ) * Real.log 2) = (2 : ℝ) ^ mm := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have e2 : (1 / 2 : ℝ) ^ mm = Real.exp (-((mm : ℝ) * Real.log 2)) := by
      rw [Real.exp_neg, e1, one_div, inv_pow]
    have e3 : -((mm : ℝ) * Real.log 2) ≤ -((c₁ * ‖Q‖ - 1) * Real.log 2) :=
      neg_le_neg (mul_le_mul_of_nonneg_right hm_lower hlog2.le)
    have e4 : -((c₁ * ‖Q‖ - 1) * Real.log 2) = Real.log 2 + -(aa * ‖Q‖) := by
      rw [haa]; ring
    have e5 : Real.exp (Real.log 2 + -(aa * ‖Q‖)) = 2 * Real.exp (-(aa * ‖Q‖)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    calc (1 / 2 : ℝ) ^ mm = Real.exp (-((mm : ℝ) * Real.log 2)) := e2
      _ ≤ Real.exp (-((c₁ * ‖Q‖ - 1) * Real.log 2)) := Real.exp_le_exp.mpr e3
      _ = Real.exp (Real.log 2 + -(aa * ‖Q‖)) := by rw [e4]
      _ = 2 * Real.exp (-(aa * ‖Q‖)) := e5
  -- the constant
  have hsplit : Real.exp (-(aa * ‖Q‖)) =
      Real.exp (-(aa * ‖Q‖ / 2)) * Real.exp (-(aa * ‖Q‖ / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hlogt := log_tail_decay haa_pos hx1
  have hfinal : B.constant * (2 * Real.log (8 * ‖Q‖) + 4) *
      (2 * (1 / 2 : ℝ) ^ (min (max 1 ⌊ε * R⌋₊) J)) ≤
      4 * B.constant * (64 / aa + 2) * Real.exp (-(aa / 2 * ‖Q‖)) := by
    have hA : -(aa / 2 * ‖Q‖) = -(aa * ‖Q‖ / 2) := by ring
    rw [hA]
    calc B.constant * (2 * Real.log (8 * ‖Q‖) + 4) *
          (2 * (1 / 2 : ℝ) ^ (min (max 1 ⌊ε * R⌋₊) J))
        ≤ B.constant * (2 * Real.log (8 * ‖Q‖) + 4) * (2 * (2 * Real.exp (-(aa * ‖Q‖)))) :=
          mul_le_mul_of_nonneg_left (by linarith [hpow]) hKG
      _ = 4 * B.constant * ((2 * Real.log (8 * ‖Q‖) + 4) * Real.exp (-(aa * ‖Q‖))) := by ring
      _ = 4 * B.constant * (((2 * Real.log (8 * ‖Q‖) + 4) * Real.exp (-(aa * ‖Q‖ / 2))) *
            Real.exp (-(aa * ‖Q‖ / 2))) := by rw [hsplit]; ring
      _ ≤ 4 * B.constant * ((64 / aa + 2) * Real.exp (-(aa * ‖Q‖ / 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlogt (Real.exp_pos _).le)
            (by positivity)
      _ = 4 * B.constant * (64 / aa + 2) * Real.exp (-(aa * ‖Q‖ / 2)) := by ring
  -- assemble
  refine (sum_range_sub_norm_le (fun j => Complex.exp (-((Real.log R : ℝ) : ℂ)) ^ j *
      (B.polynomial 0 1 j x₀).eval (((Real.log R : ℝ) : ℂ) - Complex.log q)) _ _).trans ?_
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (half_pow_Ico_le _ _ min_le_max) hKG).trans ?_
  exact hfinal

end Hilbert16.AdditiveA
