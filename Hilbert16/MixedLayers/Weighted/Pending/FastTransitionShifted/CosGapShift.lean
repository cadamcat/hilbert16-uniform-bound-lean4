import Mathlib.Analysis.Complex.Basic
/-!
# The cosine gap of two clocks under small shifts
-/

noncomputable section

namespace Hilbert16.MixedLayers

/- Proof sketch. `‖L₀‖ ≥ L₀.re ≥ 2` and `‖W₀‖ ≥ W₀.re ≥ 2` (`Complex.re_le_norm`). From `‖L - L₀‖ ≤ 1`:
`‖L‖ ≤ ‖L₀‖ + 1 ≤ 2 ‖L₀‖` and `L.re ≥ L₀.re - 1 ≥ L₀.re / 2` (`Complex.abs_re_le_norm` of `L - L₀`); likewise
`W.re ≤ W₀.re + 1 ≤ 2 W₀.re`, `W.re ≥ 1`, `‖W‖ ≥ ‖W₀‖ - 1 ≥ ‖W₀‖ / 2`. Hence
`K ‖L‖ W.re ≤ 4 K ‖L₀‖ W₀.re ≤ η ‖W₀‖ L₀.re / 4 ≤ η ‖W‖ L.re` (`mul_le_mul`, all factors nonnegative). -/
/-- A cosine gap `16 K ‖L₀‖ Re W₀ ≤ η ‖W₀‖ Re L₀` between clocks with real parts at least `2` persists, with `K`, under
shifts of both clocks by at most `1`. -/
theorem cosGap_of_near {L₀ W₀ L W : ℂ} {K η : ℝ} (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hL : ‖L - L₀‖ ≤ 1) (hW : ‖W - W₀‖ ≤ 1) (hL₀ : 2 ≤ L₀.re) (hW₀ : 2 ≤ W₀.re)
    (hgap : 16 * K * ‖L₀‖ * W₀.re ≤ η * ‖W₀‖ * L₀.re) :
    K * ‖L‖ * W.re ≤ η * ‖W‖ * L.re := by
  -- the clocks have norm at least their real parts, hence at least 2
  have hL0n : 2 ≤ ‖L₀‖ := le_trans hL₀ (Complex.re_le_norm L₀)
  have hW0n : 2 ≤ ‖W₀‖ := le_trans hW₀ (Complex.re_le_norm W₀)
  -- real parts of the two shifts lie in [-1, 1]
  have hLre := abs_le.mp (le_trans (Complex.abs_re_le_norm (L - L₀)) hL)
  have hWre := abs_le.mp (le_trans (Complex.abs_re_le_norm (W - W₀)) hW)
  rw [Complex.sub_re] at hLre hWre
  obtain ⟨hLa, hLb⟩ := hLre
  obtain ⟨hWa, hWb⟩ := hWre
  -- norms of the two shifts
  have hLn : ‖L‖ - ‖L₀‖ ≤ ‖L - L₀‖ := norm_sub_norm_le L L₀
  have hWn : ‖W₀‖ - ‖W‖ ≤ ‖W - W₀‖ := by
    have := norm_sub_norm_le W₀ W
    rwa [norm_sub_rev W₀ W] at this
  -- two-sided comparisons of the shifted clocks with the unshifted ones
  have hL1 : ‖L‖ ≤ 2 * ‖L₀‖ := by linarith
  have hW1 : W.re ≤ 2 * W₀.re := by linarith
  have hW2 : ‖W₀‖ / 2 ≤ ‖W‖ := by linarith
  have hL2 : L₀.re / 2 ≤ L.re := by linarith
  have hWnn : 0 ≤ W.re := by linarith
  have hLnn : 0 ≤ L₀.re / 2 := by linarith
  have hK2 : 0 ≤ K * (2 * ‖L₀‖) := mul_nonneg hK (by linarith)
  -- multiply the upper bound on the left and the lower bound on the right
  have h1 : K * ‖L‖ ≤ K * (2 * ‖L₀‖) := mul_le_mul_of_nonneg_left hL1 hK
  have h2 : K * ‖L‖ * W.re ≤ K * (2 * ‖L₀‖) * (2 * W₀.re) :=
    mul_le_mul h1 hW1 hWnn hK2
  have h3 : η * (‖W₀‖ / 2) * (L₀.re / 2) ≤ η * ‖W‖ * L.re :=
    mul_le_mul (mul_le_mul_of_nonneg_left hW2 hη) hL2 hLnn (mul_nonneg hη (norm_nonneg _))
  calc K * ‖L‖ * W.re ≤ K * (2 * ‖L₀‖) * (2 * W₀.re) := h2
    _ = 4 * (K * ‖L₀‖ * W₀.re) := by ring
    _ ≤ η * ‖W₀‖ * L₀.re / 4 := by linarith
    _ = η * (‖W₀‖ / 2) * (L₀.re / 2) := by ring
    _ ≤ η * ‖W‖ * L.re := h3

end Hilbert16.MixedLayers
