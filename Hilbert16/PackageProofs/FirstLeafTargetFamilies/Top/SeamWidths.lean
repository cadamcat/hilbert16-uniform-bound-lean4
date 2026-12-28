import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Common smooth widths inside the actual good collars

One exponential width formula uses the original family bound and fixed
positive epsilon values. A single exponent bounds its derivative and
reciprocal for every member, side and band on the full original ray.
Source: 02-flags.tex:581–597; 03-separation.tex:270–294,1335–1355.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Hilbert16.Blueprint
open scoped BigOperators

private theorem mul_exp_bound {A L : ℝ} (hA : 0 < A) (hL : 1 ≤ L) (c : ℝ) :
    A * Real.exp (c * L) ≤ Real.exp ((|Real.log A| + c) * L) := by
  rw [show A * Real.exp (c * L) = Real.exp (Real.log A + c * L) by
    rw [Real.exp_add, Real.exp_log hA]]
  apply Real.exp_le_exp.mpr
  nlinarith [le_abs_self (Real.log A), abs_nonneg (Real.log A)]

private theorem rate_exp_bound {A L : ℝ} (hA : 0 < A) (hL : 1 ≤ L) (N : ℕ) :
    A * L * (1 + Real.log L) ^ N ≤
      Real.exp ((|Real.log A| + (N + 1 : ℕ)) * L) := by
  have hLpos : 0 < L := by linarith
  have hlog : 1 + Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hLpos]
  have hlogpos : 0 ≤ 1 + Real.log L := by linarith [Real.log_nonneg hL]
  have hLE : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  calc
    _ ≤ A * L * L ^ N :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogpos hlog N) (by positivity)
    _ = A * L ^ (N + 1) := by rw [pow_succ]; ring
    _ ≤ A * (Real.exp L) ^ (N + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLpos.le hLE _) hA.le
    _ = A * Real.exp (((N + 1 : ℕ) : ℝ) * L) := by rw [Real.exp_nat_mul]
    _ ≤ _ := mul_exp_bound hA hL _

/-- Smooth minorant widths with one derivative and reciprocal exponent
chosen before every member and every point of the original domains. -/
theorem leaf_family_smooth_seam_widths {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b}
    (A : ControlledPacketTests F b R ℕ) (U : UniformFamilyControls A) :
    ∃ (d : ℝ) (w : ℕ → Fin m → ℝ → ℝ), 0 < d ∧
      (∀ q j, ContDiff ℝ (⊤ : ℕ∞) (w q j)) ∧
      ∀ q sign j u, ((A.test q).geometry.room sign j).start < u →
        0 < w q j u ∧ w q j u ≤ ((A.test q).geometry.room sign j).collarWidth u ∧
        |deriv (w q j) u| ≤ Real.exp (d * (A.test q).path.referenceLog j u) ∧
        1 / w q j u ≤ Real.exp (d * (A.test q).path.referenceLog j u) := by
  let c : ℝ := |Real.log A.commonBound| + (A.polylogBound + 1 : ℕ)
  let a : Fin m → ℝ := fun j => U.epsilon j / A.commonBound
  let d₀ : Fin m → ℝ := fun j =>
    |Real.log (2 * c * a j)| + |Real.log (1 / a j)| + 3 * c
  let d : ℝ := 1 + ∑ j, d₀ j
  let w : ℕ → Fin m → ℝ → ℝ := fun q j u =>
    a j * Real.exp (-(2 * c) * (A.test q).path.referenceLog j u)
  have hc : 0 < c := by dsimp [c]; positivity
  have ha : ∀ j, 0 < a j := fun j => div_pos (U.epsilon_positive j) A.commonBound_positive
  have hd₀ : ∀ j, 0 ≤ d₀ j := by intro j; dsimp [d₀]; positivity
  have hdom : ∀ j, d₀ j ≤ d := by
    intro j
    have hsum := Finset.single_le_sum (fun l _ => hd₀ l) (Finset.mem_univ j)
    dsimp [d]
    linarith
  refine ⟨d, w, by dsimp [d]; positivity, ?_, ?_⟩
  · intro q j
    exact contDiff_const.mul
      (contDiff_const.mul ((A.test q).path.referenceLog_smooth j)).exp
  · intro q sign j u hu
    let G := (A.test q).geometry
    let P := (A.test q).path
    let L := P.referenceLog j u
    have hL : 1 ≤ L := (G.reference_positive sign j j u hu).le
    have hLpos : 0 < L := by linarith
    have hrpos : 0 < P.rate j u := G.rates_positive sign j u hu
    have haj : 0 < a j := ha j
    have hfac : 0 < 2 * c * a j := by positivity
    have hlogpos : 0 ≤ 1 + Real.log L := by linarith [Real.log_nonneg hL]
    have hpoly : (1 + Real.log L) ^ G.polylogPower ≤ (1 + Real.log L) ^ A.polylogBound :=
      pow_le_pow_right₀ (by linarith [Real.log_nonneg hL]) (A.polylog_bound q)
    have hr : P.rate j u ≤ Real.exp (c * L) := by
      refine ((G.real_rate_bounds sign j j u hu).2.trans ?_).trans
        (rate_exp_bound A.commonBound_positive hL A.polylogBound)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (A.geometry_bound q) hLpos.le) hpoly
        (pow_nonneg hlogpos _) (mul_nonneg A.commonBound_positive.le hLpos.le)
    have hsq : P.rate j u ^ 2 ≤ Real.exp (2 * c * L) := by
      calc
        _ ≤ (Real.exp (c * L)) ^ 2 := pow_le_pow_left₀ hrpos.le hr 2
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hwpos : 0 < w q j u := mul_pos (ha j) (Real.exp_pos _)
    have hExp : Real.exp (-(2 * c) * L) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hwidth : w q j u ≤ (G.room sign j).collarWidth u := by
      have hformula : w q j u = U.epsilon j / (A.commonBound * Real.exp (2 * c * L)) := by
        dsimp [w, a, L, P]
        rw [show -(2 * c) * (A.test q).path.referenceLog j u =
          -(2 * c * (A.test q).path.referenceLog j u) by ring, Real.exp_neg]
        ring
      rw [hformula]
      apply le_trans _ (G.collar_width_lower sign j u hu)
      rw [U.epsilon_fixed q j]
      exact div_le_div_of_nonneg_left (U.epsilon_positive j).le
        (mul_pos G.constant_positive (sq_pos_of_pos hrpos))
        (mul_le_mul (A.geometry_bound q) hsq (sq_nonneg _) A.commonBound_positive.le)
    have href := ((P.referenceLog_smooth j).differentiable (by simp) u).hasDerivAt
    have hw : HasDerivAt (w q j)
        (a j * (Real.exp (-(2 * c) * L) * (-(2 * c) * P.rate j u))) u :=
      (href.const_mul _).exp.const_mul (a j)
    have hder : |deriv (w q j) u| ≤ Real.exp (d * L) := by
      calc
        _ = (2 * c * a j) * Real.exp (-(2 * c) * L) * P.rate j u := by
          rw [hw.deriv]
          simp only [abs_mul, abs_neg, abs_of_pos (ha j), abs_of_pos hc,
            abs_of_pos (Real.exp_pos _), abs_of_pos hrpos,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          ring
        _ ≤ (2 * c * a j) * 1 * Real.exp (c * L) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hExp hfac.le) hr hrpos.le (by simpa using hfac.le)
        _ = (2 * c * a j) * Real.exp (c * L) := by ring
        _ ≤ Real.exp ((|Real.log (2 * c * a j)| + c) * L) :=
          mul_exp_bound hfac hL c
        _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (by have := hdom j; dsimp [d₀] at this; nlinarith [abs_nonneg (Real.log (1 / a j))]) hLpos.le)
    have hinv : 1 / w q j u ≤ Real.exp (d * L) := by
      have heq : 1 / w q j u = (1 / a j) * Real.exp ((2 * c) * L) := by
        dsimp [w, L]
        rw [show -(2 * c) * P.referenceLog j u = -((2 * c) * P.referenceLog j u) by ring,
          Real.exp_neg]
        field_simp
      rw [heq]
      exact (mul_exp_bound (one_div_pos.mpr (ha j)) hL (2 * c)).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (by have := hdom j; dsimp [d₀] at this; nlinarith [abs_nonneg (Real.log (2 * c * a j))]) hLpos.le))
    exact ⟨hwpos, hwidth, hder, hinv⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
