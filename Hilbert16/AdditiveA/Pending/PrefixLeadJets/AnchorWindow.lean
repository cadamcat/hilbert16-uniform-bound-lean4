import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.PrefixShiftsBase
/-! # The outer anchors of the bins near an input -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The outer anchors of the four bins `p` near `16 L₀` lie within a factor `2` of `|Q|`, when the
principal logarithm of `Q` is a lifted logarithm `ℓ` with `|Re ℓ − L₀| ≤ 1/64` plus the logarithm of
a unit `1 + θ`, `|θ| < 1/8`.

Proof sketch: `Q ≠ 0`, so `‖Q‖ = exp (Re log Q)` (`Complex.re_log`, `Real.exp_log`, `norm_pos_iff`).
`Re log Q = Re ℓ + Real.log ‖1 + θ‖` (`hlog`, `Complex.add_re`, `Complex.re_log`) with
`7/8 ≤ ‖1 + θ‖ ≤ 9/8` (`norm_add_le`, `norm_sub_norm_le`), so `−1/7 ≤ Real.log ‖1 + θ‖ ≤ 1/8`
(`Real.log_le_sub_one_of_pos`, `Real.one_sub_inv_le_log_of_pos`). From `hp`
(`Finset.mem_Icc`, `Int.floor_le`, `Int.lt_floor_add_one`, `Int.cast_le`):
`L₀ − 1/8 ≤ p/16 ≤ L₀ + 3/16`. Hence `|p/16 − Re log Q| ≤ 1/2 < Real.log 2`
(`Real.log_two_gt_d9`), and `binAnchor p = exp (p/16)` (`PrefixShifts.lean:2394`) satisfies
`exp (−log 2) ‖Q‖ ≤ binAnchor p ≤ exp (log 2) ‖Q‖` (`Real.exp_add`, `Real.exp_le_exp`, `Real.exp_log`,
`Real.exp_neg`). Source: `06-additive.tex:1436–1450`. -/
theorem binAnchor_window {L₀ : ℝ} {p : ℤ}
    (hp : p ∈ Finset.Icc (⌊16 * L₀⌋ - 1) (⌊16 * L₀⌋ + 2)) {Q θ ℓ : ℂ} (hQ : Q ≠ 0)
    (hlog : Complex.log Q = ℓ + Complex.log (1 + θ)) (hθ : ‖θ‖ < 1 / 8)
    (hℓ : |ℓ.re - L₀| ≤ 1 / 64) :
    (1 / 2) * ‖Q‖ ≤ binAnchor p ∧ binAnchor p ≤ 2 * ‖Q‖ := by
  -- the modulus of the unit `1 + θ` lies in `(7/8, 9/8]`
  have hu_lo : 7 / 8 < ‖1 + θ‖ := by
    have h := norm_sub_le (1 + θ) θ
    rw [add_sub_cancel_right, norm_one] at h
    linarith
  have hu_hi : ‖1 + θ‖ ≤ 9 / 8 := by
    have h := norm_add_le (1 : ℂ) θ
    rw [norm_one] at h
    linarith
  have hu_pos : 0 < ‖1 + θ‖ := by linarith
  -- hence `-1/7 ≤ Real.log ‖1 + θ‖ ≤ 1/8`
  have hL_hi : Real.log ‖1 + θ‖ ≤ 1 / 8 := by
    have h := Real.log_le_sub_one_of_pos hu_pos
    linarith
  have hL_lo : -(1 / 7) ≤ Real.log ‖1 + θ‖ := by
    have h1 := Real.one_sub_inv_le_log_of_pos hu_pos
    have h2 : ‖1 + θ‖⁻¹ ≤ 8 / 7 := by
      rw [inv_eq_one_div, div_le_iff₀ hu_pos]
      linarith
    linarith
  -- the real logarithm `R` of `‖Q‖`, and `‖Q‖ = exp R`
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = Real.log ‖Q‖ := ⟨_, rfl⟩
  have hQn : 0 < ‖Q‖ := norm_pos_iff.mpr hQ
  have hQexp : ‖Q‖ = Real.exp R := by
    rw [hRdef, Real.exp_log hQn]
  have hR : R = ℓ.re + Real.log ‖1 + θ‖ := by
    rw [hRdef, ← Complex.log_re Q, hlog, Complex.add_re, Complex.log_re]
  -- the bounds on the integer `p`
  obtain ⟨hp1, hp2⟩ := Finset.mem_Icc.mp hp
  have hf1 := Int.floor_le (16 * L₀)
  have hf2 := Int.lt_floor_add_one (16 * L₀)
  have hp1' : ((⌊16 * L₀⌋ : ℤ) : ℝ) - 1 ≤ (p : ℝ) := by exact_mod_cast hp1
  have hp2' : (p : ℝ) ≤ ((⌊16 * L₀⌋ : ℤ) : ℝ) + 2 := by exact_mod_cast hp2
  obtain ⟨hℓ1, hℓ2⟩ := abs_le.mp hℓ
  -- the difference `p/16 - R` lies in `[-3/10, 3/10]`
  have hD1 : (p : ℝ) / 16 - R ≤ 3 / 10 := by linarith
  have hD2 : -(3 / 10) ≤ (p : ℝ) / 16 - R := by linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hexp2 : Real.exp (Real.log 2) = 2 := Real.exp_log two_pos
  have hA : Real.exp (-Real.log 2) ≤ Real.exp ((p : ℝ) / 16 - R) :=
    Real.exp_le_exp.mpr (by linarith)
  have hB : Real.exp ((p : ℝ) / 16 - R) ≤ Real.exp (Real.log 2) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg, hexp2] at hA
  rw [hexp2] at hB
  have hkey : binAnchor p = ‖Q‖ * Real.exp ((p : ℝ) / 16 - R) := by
    rw [hQexp, binAnchor, ← Real.exp_add]
    congr 1
    ring
  rw [hkey]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hA hQn.le]
  · nlinarith [mul_le_mul_of_nonneg_left hB hQn.le]

end Hilbert16.AdditiveA
