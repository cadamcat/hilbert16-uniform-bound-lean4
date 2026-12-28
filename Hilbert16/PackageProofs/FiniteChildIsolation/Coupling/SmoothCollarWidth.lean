import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.Blueprint.FlagGeometry
/-!
# Smooth widths inside the original good collars

An exponential minorant of the quadratic rate scale is smooth on the whole
real line. Its derivative and reciprocal have exponential bounds throughout
the original forward ray.
Source: 02-flags.tex:581–597; 03-separation.tex:270–294.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.Coupling

open Set Filter Hilbert16.Blueprint

/-- A positive fixed factor is absorbed using the same reference logarithm. -/
theorem mul_exp_le_exp_reference {A L : ℝ} (hA : 0 < A) (hL : 1 ≤ L) (b : ℝ) :
    A * Real.exp (b * L) ≤ Real.exp ((|Real.log A| + b) * L) := by
  calc
    A * Real.exp (b * L) = Real.exp (Real.log A + b * L) := by
      rw [Real.exp_add, Real.exp_log hA]
    _ ≤ Real.exp ((|Real.log A| + b) * L) := by
      apply Real.exp_le_exp.mpr
      nlinarith [le_abs_self (Real.log A), abs_nonneg (Real.log A)]

/-- The actual polynomial-logarithmic rate bound has a single exponential
majorant for every reference value greater than one. -/
theorem polylog_rate_le_exp {A L : ℝ} (hA : 0 < A) (hL : 1 ≤ L) (d : ℕ) :
    A * L * (1 + Real.log L) ^ d ≤
      Real.exp ((|Real.log A| + (d + 1 : ℕ)) * L) := by
  have hLpos : 0 < L := by linarith
  have hlog : 1 + Real.log L ≤ L := by
    linarith [Real.log_le_sub_one_of_pos hLpos]
  have hlogpos : 0 ≤ 1 + Real.log L := by linarith [Real.log_nonneg hL]
  have hpoly := pow_le_pow_left₀ hlogpos hlog d
  have hLE : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  calc
    A * L * (1 + Real.log L) ^ d ≤ A * L * L ^ d :=
      mul_le_mul_of_nonneg_left hpoly (mul_nonneg hA.le hLpos.le)
    _ = A * L ^ (d + 1) := by rw [pow_succ]; ring
    _ ≤ A * (Real.exp L) ^ (d + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLpos.le hLE _) hA.le
    _ = A * Real.exp (((d + 1 : ℕ) : ℝ) * L) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp ((|Real.log A| + (d + 1 : ℕ)) * L) :=
      mul_exp_le_exp_reference hA hL _

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- A smooth positive width inside the same collar, with derivative and
reciprocal bounds on its entire original ray. -/
theorem exists_smooth_collar_width (G : AngularGeometry P) (sign : Bool) (j : Fin m) :
    ∃ (w : ℝ → ℝ) (c : ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) w (Set.Ioi (G.room sign j).start) ∧
      ∀ u, (G.room sign j).start < u →
        0 < w u ∧ w u ≤ (G.room sign j).collarWidth u ∧
        |deriv w u| ≤ Real.exp (c * P.referenceLog j u) ∧
        1 / w u ≤ Real.exp (c * P.referenceLog j u) := by
  let a := G.epsilon j / G.constant
  let c : ℝ := |Real.log G.constant| + (G.polylogPower + 1 : ℕ)
  let w : ℝ → ℝ := fun u => a * Real.exp (-(2 * c) * P.referenceLog j u)
  have ha : 0 < a := div_pos (G.epsilon_positive j) G.constant_positive
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hb : 0 < 2 * c * a := by positivity
  have hi : 0 < 1 / a := one_div_pos.mpr ha
  let d := max (|Real.log (2 * c * a)| + c) (|Real.log (1 / a)| + 2 * c)
  refine ⟨w, d, ?_, fun u hu => ?_⟩
  · have harg : ContDiff ℝ (⊤ : ℕ∞)
        (fun u => -(2 * c) * P.referenceLog j u) :=
      contDiff_const.mul (P.referenceLog_smooth j)
    exact (contDiff_const.mul harg.exp).contDiffOn
  · let L := P.referenceLog j u
    have hL : 1 ≤ L := (G.reference_positive sign j j u hu).le
    have hLpos : 0 < L := by linarith
    have hrpos := G.rates_positive sign j u hu
    have hr : P.rate j u ≤ Real.exp (c * L) :=
      (G.real_rate_bounds sign j j u hu).2.trans
        (polylog_rate_le_exp G.constant_positive hL G.polylogPower)
    have hsq : (P.rate j u) ^ 2 ≤ Real.exp (2 * c * L) := by
      have h := pow_le_pow_left₀ hrpos.le hr 2
      calc
        (P.rate j u) ^ 2 ≤ (Real.exp (c * L)) ^ 2 := h
        _ = Real.exp (2 * c * L) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hwpos : 0 < w u := mul_pos ha (Real.exp_pos _)
    have hExp : Real.exp (-(2 * c) * L) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hwformula : w u = G.epsilon j / (G.constant * Real.exp (2 * c * L)) := by
      dsimp [w, a, L]
      rw [show -(2 * c) * P.referenceLog j u = -(2 * c * P.referenceLog j u) by ring,
        Real.exp_neg]
      ring
    have hwle : w u ≤ (G.room sign j).collarWidth u := by
      rw [hwformula]
      apply le_trans _ (G.collar_width_lower sign j u hu)
      exact div_le_div_of_nonneg_left (G.epsilon_positive j).le
        (mul_pos G.constant_positive (sq_pos_of_pos hrpos))
        (mul_le_mul_of_nonneg_left hsq G.constant_positive.le)
    have href := ((P.referenceLog_smooth j).differentiable (by simp) u).hasDerivAt
    have harg : HasDerivAt (fun v => -(2 * c) * P.referenceLog j v)
        (-(2 * c) * P.rate j u) u := href.const_mul _
    have hw : HasDerivAt w
        (a * (Real.exp (-(2 * c) * L) * (-(2 * c) * P.rate j u))) u :=
      harg.exp.const_mul a
    have hder : |deriv w u| ≤ Real.exp (d * L) := by
      calc
        |deriv w u| = (2 * c * a) * Real.exp (-(2 * c) * L) * P.rate j u := by
          rw [hw.deriv]
          simp only [abs_mul, abs_neg, abs_of_pos ha, abs_of_pos hc,
            abs_of_pos (Real.exp_pos _), abs_of_pos hrpos,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          ring
        _ ≤ (2 * c * a) * 1 * Real.exp (c * L) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hExp hb.le
          · exact hr
          · exact hrpos.le
          · exact mul_nonneg hb.le zero_le_one
        _ = (2 * c * a) * Real.exp (c * L) := by ring
        _ ≤ Real.exp ((|Real.log (2 * c * a)| + c) * L) :=
          mul_exp_le_exp_reference hb hL c
        _ ≤ Real.exp (d * L) := Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hLpos.le)
    have hrec : 1 / w u ≤ Real.exp (d * L) := by
      have heq : 1 / w u = (1 / a) * Real.exp ((2 * c) * L) := by
        dsimp [w, L]
        rw [show -(2 * c) * P.referenceLog j u = -((2 * c) * P.referenceLog j u) by ring,
          Real.exp_neg]
        field_simp
      rw [heq]
      exact (mul_exp_le_exp_reference hi hL (2 * c)).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hLpos.le))
    exact ⟨hwpos, hwle, hder, hrec⟩

end Hilbert16.PackageProofs.FiniteChildIsolation.Coupling
