import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.HigherInterpolationBoundsGoal
import Hilbert16.Blueprint.FlagCalculus.Interpolation.ComplexPathJet
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBasis
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBump
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationEven
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationInitial
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationJetSize
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationOdd
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.InterpolationBasis
import Hilbert16.ImplicitRoots.InterpolationCoefficients
import Hilbert16.ImplicitRoots.InterpolationFunctions
namespace Hilbert16.Blueprint

open scoped Topology Real Nat

section Helpers

variable {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}
  {D : OrdinaryInterpolationDatum Q} {c c₀ C : ℝ}

private theorem normalized_interpolation_iSize_le
    (hC : 0 < C) (D : OrdinaryInterpolationDatum Q) (c₀ : ℝ) (hc₀ : 0 ≤ c₀)
    (I : LowerJetInterpolant Q D c c₀ C) :
    Hilbert16.ImplicitRoots.iSize Q (fun a => if a = 0 then 0 else I.coefficient a)
      I.evenCorrection I.oddCorrection ≤
        (((Q.matchOrder + 1 : ℕ) : ℝ) * C + C) * interpolationAmplitude D c₀ := by
  let X : ℝ := c₀ * ‖D.jet 0 - b‖ + interpolationJetSize D
  let Y : ℝ := (1 + Q.targetError) *
    |D.height| ^ (Q.errorOrder - Q.lowerOrder - 2)
  have hjet : 0 ≤ interpolationJetSize D := by
    unfold interpolationJetSize
    exact Finset.sum_nonneg fun a _ => by split_ifs <;> positivity
  have hX : 0 ≤ X := by
    dsimp [X]
    exact add_nonneg (mul_nonneg hc₀ (norm_nonneg _)) hjet
  have hY : 0 ≤ Y := by
    dsimp [Y]
    have htarget : 0 ≤ 1 + Q.targetError := by linarith [Q.targetError_nonnegative]
    positivity
  have hamp : interpolationAmplitude D c₀ = X + Y := by
    simp [X, Y, interpolationAmplitude]
  have hXamp : X ≤ interpolationAmplitude D c₀ := by
    rw [hamp]
    linarith [hY]
  have hYamp : Y ≤ interpolationAmplitude D c₀ := by
    rw [hamp]
    linarith [hX]
  have hcoeff : ∀ a ∈ Finset.range (Q.matchOrder + 1),
      ‖(if a = 0 then (0 : Space n) else I.coefficient a)‖ ≤ C * X := by
    intro a ha
    by_cases ha0 : a = 0
    · simpa [ha0] using mul_nonneg hC.le hX
    · have ha_le : a ≤ Q.matchOrder := by
        have hlt := Finset.mem_range.mp ha
        omega
      simpa [ha0, X] using I.coefficient_bound a (Nat.pos_of_ne_zero ha0) ha_le
  have hsum :
      (∑ a ∈ Finset.range (Q.matchOrder + 1),
        ‖(if a = 0 then (0 : Space n) else I.coefficient a)‖) ≤
        ((Q.matchOrder + 1 : ℕ) : ℝ) * (C * X) := by
    calc
      _ ≤ ∑ a ∈ Finset.range (Q.matchOrder + 1), C * X :=
        Finset.sum_le_sum hcoeff
      _ = ((Q.matchOrder + 1 : ℕ) : ℝ) * (C * X) := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsumAmp :
      (∑ a ∈ Finset.range (Q.matchOrder + 1),
        ‖(if a = 0 then (0 : Space n) else I.coefficient a)‖) ≤
        (((Q.matchOrder + 1 : ℕ) : ℝ) * C) * interpolationAmplitude D c₀ := by
    calc
      _ ≤ ((Q.matchOrder + 1 : ℕ) : ℝ) * (C * X) := hsum
      _ = (((Q.matchOrder + 1 : ℕ) : ℝ) * C) * X := by ring
      _ ≤ (((Q.matchOrder + 1 : ℕ) : ℝ) * C) * interpolationAmplitude D c₀ :=
        mul_le_mul_of_nonneg_left hXamp (by positivity)
  have hcorr : ‖I.evenCorrection‖ + ‖I.oddCorrection‖ ≤ C * Y := by
    calc
      _ ≤ C * (1 + Q.targetError) *
          |D.height| ^ (Q.errorOrder - Q.lowerOrder - 2) := I.correction_bound
      _ = C * Y := by dsimp [Y]; ring
  have hcorrAmp : ‖I.evenCorrection‖ + ‖I.oddCorrection‖ ≤
      C * interpolationAmplitude D c₀ :=
    hcorr.trans (mul_le_mul_of_nonneg_left hYamp hC.le)
  unfold Hilbert16.ImplicitRoots.iSize
  calc
    _ = (∑ a ∈ Finset.range (Q.matchOrder + 1),
          ‖(if a = 0 then (0 : Space n) else I.coefficient a)‖) +
          (‖I.evenCorrection‖ + ‖I.oddCorrection‖) := by ring
    _ ≤ (((Q.matchOrder + 1 : ℕ) : ℝ) * C) * interpolationAmplitude D c₀ +
          C * interpolationAmplitude D c₀ := add_le_add hsumAmp hcorrAmp
    _ = (((Q.matchOrder + 1 : ℕ) : ℝ) * C + C) * interpolationAmplitude D c₀ := by ring

private lemma pow_sub_one_le_max_pow {c₀ c : ℝ} (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c) (k : ℕ) :
    c₀ ^ (k - 1) ≤ max 1 (c ^ (k - 1)) :=
  (pow_le_pow_left₀ hc₀ hc (k - 1)).trans (le_max_right 1 (c ^ (k - 1)))

private lemma pow_le_max_pow_mul {c₀ c : ℝ} (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c) {k : ℕ} (hk : k ≠ 0) :
    c₀ ^ k ≤ max 1 (c ^ (k - 1)) * c₀ := by
  have hk1 : k = k - 1 + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)).symm
  nth_rw 1 [hk1]
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_sub_one_le_max_pow hc₀ hc k) hc₀

private lemma norm_iteratedDeriv_bumpC_le_all_scales {c c₀ W : ℝ} (hc₀ : 0 < c₀) (hc : c₀ ≤ c)
    (hcW : c₀ * W ≤ Real.pi / 8) {k : ℕ} (hk : k ≠ 0) {w : ℂ} (hw : |w.im| < W) :
    ‖iteratedDeriv k (Hilbert16.ImplicitRoots.bumpC c₀) w‖ ≤
      Hilbert16.ImplicitRoots.bumpConst k * max 1 (c ^ (k - 1)) * c₀ := by
  refine (Hilbert16.ImplicitRoots.norm_iteratedDeriv_bumpC_le hc₀ hcW k hw).trans ?_
  have hpow := pow_le_max_pow_mul hc₀.le hc hk
  have hb0 := Hilbert16.ImplicitRoots.bumpConst_nonneg k
  unfold Hilbert16.ImplicitRoots.bumpConst
  rw [show 8 * c₀ / Real.pi = (8 / Real.pi) * c₀ by ring, mul_pow, ← mul_assoc]
  have hpos : 0 ≤ (k.factorial : ℝ) * 2 * (8 / Real.pi) ^ k := by
    unfold Hilbert16.ImplicitRoots.bumpConst at hb0
    exact hb0
  calc
    (k.factorial : ℝ) * 2 * (8 / Real.pi) ^ k * c₀ ^ k ≤
        (k.factorial : ℝ) * 2 * (8 / Real.pi) ^ k * (max 1 (c ^ (k - 1)) * c₀) :=
      mul_le_mul_of_nonneg_left hpow hpos
    _ = (k.factorial : ℝ) * 2 * (8 / Real.pi) ^ k * max 1 (c ^ (k - 1)) * c₀ := by ring

private lemma norm_iteratedDeriv_iFun_le_all_scales (D : OrdinaryInterpolationDatum Q)
    {c c₀ W : ℝ} (hc₀ : 0 < c₀) (hc : c₀ ≤ c) (hW : 0 < W) (hcW : c * W ≤ Real.pi / 8)
    (coeff : ℕ → Space n) (ev od : Space n) (j : Fin n) {k : ℕ} (hk : k ≠ 0)
    {z : ℂ} (hz : |z.im| < W) :
    ‖iteratedDeriv k (fun z => Hilbert16.ImplicitRoots.iFun D c c₀ coeff ev od z j) z‖ ≤
      Hilbert16.ImplicitRoots.bumpConst k * max 1 (c ^ (k - 1)) * c₀ * ‖D.jet 0 - b‖ +
        Hilbert16.ImplicitRoots.basisConst W k * Hilbert16.ImplicitRoots.iSize Q coeff ev od := by
  have hc0 : 0 ≤ c := hc₀.le.trans hc
  have hzp : z ∈ Hilbert16.ImplicitRoots.poleFree c := by
    show c * |z.im| < Real.pi / 2
    nlinarith [mul_le_mul_of_nonneg_left hz.le hc0, Real.pi_pos]
  have hzw : |(z - (D.anchor : ℂ)).im| < W := by simpa using hz
  have hc₀W : c₀ * W ≤ Real.pi / 8 := le_trans (mul_le_mul_of_nonneg_right hc hW.le) hcW
  rw [Hilbert16.ImplicitRoots.iteratedDeriv_iFun D hc₀.le hc coeff ev od j hk hzp]
  have hB : ∀ a, ‖iteratedDeriv k (Hilbert16.ImplicitRoots.basisC c c₀ a) (z - D.anchor)‖ ≤
      Hilbert16.ImplicitRoots.basisConst W k :=
    fun a => Hilbert16.ImplicitRoots.norm_iteratedDeriv_basisC_le hc₀.le hc hW hcW a k hzw
  have hb : ‖iteratedDeriv k (Hilbert16.ImplicitRoots.bumpC c₀) (z - D.anchor)‖ ≤
      Hilbert16.ImplicitRoots.bumpConst k * max 1 (c ^ (k - 1)) * c₀ :=
    norm_iteratedDeriv_bumpC_le_all_scales hc₀ hc hc₀W hk hzw
  have hK := Hilbert16.ImplicitRoots.basisConst_nonneg hW k
  have h1 : ‖iteratedDeriv k (Hilbert16.ImplicitRoots.bumpC c₀) (z - D.anchor) *
      ((D.jet 0 j - b j : ℝ) : ℂ)‖ ≤
      Hilbert16.ImplicitRoots.bumpConst k * max 1 (c ^ (k - 1)) * c₀ * ‖D.jet 0 - b‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hb (Hilbert16.ImplicitRoots.abs_sub_le_norm_offset D j) (abs_nonneg _)
      (mul_nonneg (mul_nonneg (Hilbert16.ImplicitRoots.bumpConst_nonneg k)
        (le_trans zero_le_one (le_max_left 1 _))) hc₀.le)
  have h2 : ‖∑ a ∈ Finset.range (Q.matchOrder + 1),
      (if a = 0 then 0 else (coeff a j : ℂ) * iteratedDeriv k (Hilbert16.ImplicitRoots.basisC c c₀ a) (z - D.anchor))‖ ≤
      ∑ a ∈ Finset.range (Q.matchOrder + 1), Hilbert16.ImplicitRoots.basisConst W k * ‖coeff a‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    split_ifs
    · rw [norm_zero]; positivity
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul (hB a) (Hilbert16.ImplicitRoots.abs_apply_le_norm _ j) (abs_nonneg _) hK
  have h3 : ∀ (v : Space n) (a : ℕ),
      ‖(v j : ℂ) * iteratedDeriv k (Hilbert16.ImplicitRoots.basisC c c₀ a) (z - D.anchor)‖ ≤
        Hilbert16.ImplicitRoots.basisConst W k * ‖v‖ := by
    intro v a
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul (hB a) (Hilbert16.ImplicitRoots.abs_apply_le_norm _ j) (abs_nonneg _) hK
  calc _ ≤ ‖iteratedDeriv k (Hilbert16.ImplicitRoots.bumpC c₀) (z - D.anchor) * ((D.jet 0 j - b j : ℝ) : ℂ)‖ +
        ‖∑ a ∈ Finset.range (Q.matchOrder + 1),
          (if a = 0 then 0 else (coeff a j : ℂ) * iteratedDeriv k (Hilbert16.ImplicitRoots.basisC c c₀ a) (z - D.anchor))‖ +
        ‖(ev j : ℂ) * iteratedDeriv k (Hilbert16.ImplicitRoots.basisC c c₀ (interpolationEven Q.lowerOrder)) (z - D.anchor)‖ +
        ‖(od j : ℂ) * iteratedDeriv k (Hilbert16.ImplicitRoots.basisC c c₀ (interpolationOdd Q.lowerOrder)) (z - D.anchor)‖ :=
        norm_add₄_le
    _ ≤ Hilbert16.ImplicitRoots.bumpConst k * max 1 (c ^ (k - 1)) * c₀ * ‖D.jet 0 - b‖ +
        (∑ a ∈ Finset.range (Q.matchOrder + 1), Hilbert16.ImplicitRoots.basisConst W k * ‖coeff a‖) +
        Hilbert16.ImplicitRoots.basisConst W k * ‖ev‖ + Hilbert16.ImplicitRoots.basisConst W k * ‖od‖ := by
        exact add_le_add (add_le_add (add_le_add h1 h2) (h3 ev _)) (h3 od _)
    _ = _ := by rw [← Finset.mul_sum]; unfold Hilbert16.ImplicitRoots.iSize; ring

end Helpers

/-- Copy higher_interpolation_bounds_proof and its coefficient-size bound.
For positive k use c0^k <= max(1,c^(k-1))*c0, so the bump derivative
constant gains that fixed factor. The basis Cauchy bounds need only
c*width<=pi/8. Sum the finitely many scaled constants as before; c is
fixed, not varied with the datum. No scale<=1 assumption is needed.
Source: 04-calculus.tex:751–786. -/
theorem higher_interpolation_bounds_all_scales :
∀ (n : ℕ) (b : Space n) (Q : OrdinaryInterpolationRequest n b) (c C : ℝ),
    0 < c → 0 < C → c * Q.width ≤ Real.pi / 8 →
    ∀ N : ℕ, ∃ K : ℝ, 0 < K ∧
      ∀ (D : OrdinaryInterpolationDatum Q) (c₀ : ℝ), 0 < c₀ → c₀ ≤ c →
      ∀ I : LowerJetInterpolant Q D c c₀ C,
      ∀ a : ℕ, 0 < a → a ≤ N → ∀ (j : Fin n) (z : ℂ), z ∈ I.test.domain →
        ‖complexPathJet a (fun w => I.test.value w j) z‖ ≤
          K * interpolationAmplitude D c₀ := by
  intro n b Q c C hc hC hcW N
  let derivativeConstant : ℕ → ℝ := fun k =>
    Hilbert16.ImplicitRoots.bumpConst k * max 1 (c ^ (k - 1)) +
      Hilbert16.ImplicitRoots.basisConst Q.width k *
        (((Q.matchOrder + 1 : ℕ) : ℝ) * C + C)
  let K : ℝ := 1 + ∑ k ∈ Finset.range (N + 1), derivativeConstant k
  have hderivativeConstant_nonneg : ∀ k ∈ Finset.range (N + 1),
      0 ≤ derivativeConstant k := by
    intro k _
    have hb := Hilbert16.ImplicitRoots.bumpConst_nonneg k
    have hB := Hilbert16.ImplicitRoots.basisConst_nonneg Q.width_positive k
    have hm : 0 ≤ max 1 (c ^ (k - 1)) := le_trans zero_le_one (le_max_left 1 _)
    positivity
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range (N + 1), derivativeConstant k :=
    Finset.sum_nonneg fun k hk => hderivativeConstant_nonneg k hk
  have hK : 0 < K := by
    dsimp [K]
    linarith
  refine ⟨K, hK, ?_⟩
  intro D c₀ hc₀ hc₀c I a ha haN j z hz
  let normalizedCoefficient : ℕ → Space n := fun k =>
    if k = 0 then 0 else I.coefficient k
  have hinitial : ∀ w : ℂ,
      interpolationInitial D c c₀ I.coefficient w j =
        interpolationInitial D c c₀ normalizedCoefficient w j := by
    intro w
    simp only [interpolationInitial]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk0 : k = 0 <;> simp [hk0, normalizedCoefficient]
  have hfun : (fun w : ℂ => I.test.value w j) =
      (fun w => Hilbert16.ImplicitRoots.iFun D c c₀ normalizedCoefficient
        I.evenCorrection I.oddCorrection w j) := by
    funext w
    rw [I.formula]
    rw [hinitial w]
    rfl
  have hpath : complexPathJet a (fun w => I.test.value w j) =
      iteratedDeriv a (fun w => I.test.value w j) := by
    rw [iteratedDeriv_eq_iterate]
    rfl
  have hzW : |z.im| < Q.width := by
    rw [I.domain] at hz
    exact hz
  have hoff : c₀ * ‖D.jet 0 - b‖ ≤ interpolationAmplitude D c₀ := by
    unfold interpolationAmplitude
    have hjet : 0 ≤ interpolationJetSize D := by
      unfold interpolationJetSize
      exact Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
    have htail : 0 ≤ (1 + Q.targetError) *
        |D.height| ^ (Q.errorOrder - Q.lowerOrder - 2) := by
      have htarget : 0 ≤ 1 + Q.targetError := by linarith [Q.targetError_nonnegative]
      positivity
    linarith [mul_nonneg hc₀.le (norm_nonneg (D.jet 0 - b))]
  have hamp_nonneg : 0 ≤ interpolationAmplitude D c₀ :=
    le_trans (mul_nonneg hc₀.le (norm_nonneg (D.jet 0 - b))) hoff
  have hsize := normalized_interpolation_iSize_le hC D c₀ hc₀.le I
  have hderiv := norm_iteratedDeriv_iFun_le_all_scales (D := D)
    (hc₀ := hc₀) (hc := hc₀c) (hW := Q.width_positive) (hcW := hcW)
    (coeff := normalizedCoefficient) (ev := I.evenCorrection) (od := I.oddCorrection)
    (j := j) (hk := ne_of_gt ha) (hz := hzW)
  have hmem : a ∈ Finset.range (N + 1) := by
    simp only [Finset.mem_range]
    omega
  have hsum_le := Finset.single_le_sum
    (f := derivativeConstant) hderivativeConstant_nonneg hmem
  have hKbound : derivativeConstant a ≤ K := by
    dsimp [K]
    linarith
  calc
    ‖complexPathJet a (fun w => I.test.value w j) z‖ =
        ‖iteratedDeriv a (fun w =>
          Hilbert16.ImplicitRoots.iFun D c c₀ normalizedCoefficient
            I.evenCorrection I.oddCorrection w j) z‖ := by
      rw [hpath, hfun]
    _ ≤ Hilbert16.ImplicitRoots.bumpConst a * max 1 (c ^ (a - 1)) * c₀ * ‖D.jet 0 - b‖ +
        Hilbert16.ImplicitRoots.basisConst Q.width a *
          Hilbert16.ImplicitRoots.iSize Q normalizedCoefficient
            I.evenCorrection I.oddCorrection := hderiv
    _ ≤ Hilbert16.ImplicitRoots.bumpConst a * max 1 (c ^ (a - 1)) * interpolationAmplitude D c₀ +
        Hilbert16.ImplicitRoots.basisConst Q.width a *
          ((((Q.matchOrder + 1 : ℕ) : ℝ) * C + C) * interpolationAmplitude D c₀) := by
      apply add_le_add
      · calc
          _ = (Hilbert16.ImplicitRoots.bumpConst a * max 1 (c ^ (a - 1))) *
              (c₀ * ‖D.jet 0 - b‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hoff
            (mul_nonneg (Hilbert16.ImplicitRoots.bumpConst_nonneg a)
              (le_trans zero_le_one (le_max_left 1 _)))
      · exact mul_le_mul_of_nonneg_left hsize
          (Hilbert16.ImplicitRoots.basisConst_nonneg Q.width_positive a)
    _ = derivativeConstant a * interpolationAmplitude D c₀ := by
      dsimp [derivativeConstant]
      ring
    _ ≤ K * interpolationAmplitude D c₀ :=
      mul_le_mul_of_nonneg_right hKbound hamp_nonneg

end Hilbert16.Blueprint
