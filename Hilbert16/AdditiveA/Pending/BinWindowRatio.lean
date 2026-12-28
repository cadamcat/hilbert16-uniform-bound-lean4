import Hilbert16.AdditiveA.ChargeData
/-! # The ratio margin on the four bins of a window -/

noncomputable section

namespace Hilbert16.AdditiveA

/- Proof sketch. From `hp`, `p ≤ ⌊16 L0⌋ + 2 ≤ 16 L0 + 2` (`Int.floor_le`), and `16 L0 < 16 Lx + 1/2`
(`abs_lt.mp hwin`), so `p / 16 < Lx + 5/32` and `exp (p/16) < exp (5/32) · exp Lx`
(`Real.exp_lt_exp`, `Real.exp_add`). `exp (5/32) < 2` (`Real.exp_lt_one_add…` or
`Real.exp_bound`; any bound `< 4` suffices). `0 < B` from `h` (`0 ≤ A exp Lx`). Then
`A exp (p/16) ≤ exp (5/32) · (A exp Lx) < 2 · 16 B ≤ 64 B` (`mul_le_mul_of_nonneg_left`, `hA`).
As `norm_lt_binAnchor_of_window` (`PrefixShifts.lean`). -/
/-- On the four bins of a window (`p` within `⌊16 L0⌋ - 1 … ⌊16 L0⌋ + 2`, `|16 Lx - 16 L0| < 1/2`), a ratio
margin `A e^{Lx} < 16 B` gives `A e^{p/16} < 64 B` (`binAnchor p = e^{p/16}`).
Source: `06-additive.tex:1077–1078,1209–1230,1321–1335`. -/
theorem mul_exp_lt_of_binWindow {L0 Lx A B : ℝ} {p : ℤ} (hA : 0 ≤ A)
    (h : A * Real.exp Lx < 16 * B) (hwin : |16 * Lx - 16 * L0| < 1 / 2)
    (hp : p ∈ Finset.Icc (⌊16 * L0⌋ - 1) (⌊16 * L0⌋ + 2)) :
    A * Real.exp ((p : ℝ) / 16) < 64 * B := by
  have hmem := Finset.mem_Icc.mp hp
  have hple : (p : ℝ) ≤ (⌊16 * L0⌋ : ℝ) + 2 := by
    have hz : p ≤ ⌊16 * L0⌋ + 2 := hmem.2
    exact_mod_cast hz
  have hfl : (⌊16 * L0⌋ : ℝ) ≤ 16 * L0 := Int.floor_le _
  obtain ⟨h1, _⟩ := abs_lt.mp hwin
  have hkey : (p : ℝ) / 16 ≤ Lx + 5 / 32 := by linarith
  have hexp : Real.exp ((p : ℝ) / 16) ≤ Real.exp Lx * Real.exp (5 / 32) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hkey
  have h532 : Real.exp (5 / 32) < 4 :=
    lt_trans (Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)) (by norm_num)
  have hX : 0 ≤ A * Real.exp Lx := mul_nonneg hA (Real.exp_pos _).le
  calc A * Real.exp ((p : ℝ) / 16)
      ≤ A * (Real.exp Lx * Real.exp (5 / 32)) := mul_le_mul_of_nonneg_left hexp hA
    _ = Real.exp (5 / 32) * (A * Real.exp Lx) := by ring
    _ ≤ 4 * (A * Real.exp Lx) := mul_le_mul_of_nonneg_right h532.le hX
    _ < 4 * (16 * B) := mul_lt_mul_of_pos_left h (by norm_num)
    _ = 64 * B := by ring

end Hilbert16.AdditiveA
