import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Basic
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.TailDefs
/-!
# Summing the tail bounds of the trees against the tree majorant
-/

noncomputable section

namespace Hilbert16.MixedLayers

/- Proof sketch. For each `i`: `‖w i * c i - w i * R i‖ = ‖w i‖ ‖c i - R i‖ ≤ ‖w i‖ K smallTailBudget f (r i) e^E`, and
`‖w i‖ smallTailBudget f (r i) ≤ maj i / (r i)! * (32 / (9 (f + 4)))^(r i) ≤ maj i / (r i)!` (from `hw`:
`‖w i‖ ≤ maj i / (1 + 4/f)^(r i)`; `(32/(9f)) / (1 + 4/f) = 32/(9(f+4)) ≤ 1`; `pow_le_one₀`). So
`‖w i * (c i - R i)‖ ≤ K e^E * (maj i / (r i)!)`, summable (`hmaj.mul_left`), hence `w * (c - R)` is summable
(`Summable.of_norm_bounded`), `w R = w c - w (c - R)` is summable (`hc.sub`), and
`∑' w c - ∑' w R = ∑' w (c - R)` (`tsum_sub`), whose norm is at most `∑' K e^E maj/r!` (`norm_tsum_le_tsum_norm`,
`Summable.tsum_le_tsum`, `tsum_mul_left`); rearrange to `K * (∑' maj/r!) * e^E`. -/
/-- Weighted per-tree tail bounds with the factorial budget sum against the tree majorant. -/
theorem summable_and_norm_tsum_sub_le_of_tail {ι : Type*} (w c R : ι → ℂ) (r : ι → ℕ) (maj : ι → ℝ)
    {f K E : ℝ} (hf : 0 < f) (hK : 0 ≤ K)
    (hw : ∀ i, ‖w i‖ * (1 + 4 / f) ^ r i ≤ maj i)
    (hmaj : Summable (fun i => maj i / ((r i).factorial : ℝ)))
    (hc : Summable (fun i => w i * c i))
    (htail : ∀ i, ‖c i - R i‖ ≤ K * smallTailBudget f (r i) * Real.exp E) :
    Summable (fun i => w i * R i) ∧
      ‖∑' i, w i * c i - ∑' i, w i * R i‖ ≤ K * (∑' i, maj i / ((r i).factorial : ℝ)) * Real.exp E := by
  -- Constants: `1 + 4/f > 0`, `q := 32/(9(f+4)) ∈ [0, 1]`, and `32/(9f) = (1 + 4/f) * q`.
  have hfne : f ≠ 0 := hf.ne'
  have hf4 : 0 < f + 4 := by linarith
  have hf4ne : f + 4 ≠ 0 := hf4.ne'
  have hf1 : 0 < 1 + 4 / f := by
    have := div_pos (show (0:ℝ) < 4 by norm_num) hf
    linarith
  have hq0 : 0 ≤ 32 / (9 * (f + 4)) := div_nonneg (by norm_num) (by linarith)
  have hq1 : 32 / (9 * (f + 4)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have hsplit : 32 / (9 * f) = (1 + 4 / f) * (32 / (9 * (f + 4))) := by
    field_simp
  have hKE : 0 ≤ K * Real.exp E := mul_nonneg hK (Real.exp_pos E).le
  -- Per-term bound: `‖w i * (c i - R i)‖ ≤ K e^E maj i / r!`.
  have hbound : ∀ i, ‖w i * (c i - R i)‖ ≤ K * Real.exp E * (maj i / ((r i).factorial : ℝ)) := by
    intro i
    have hfac : (0:ℝ) < ((r i).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (r i)
    have hwi : 0 ≤ ‖w i‖ * (1 + 4 / f) ^ r i := mul_nonneg (norm_nonneg _) (pow_nonneg hf1.le _)
    have hmaj_nonneg : 0 ≤ maj i := le_trans hwi (hw i)
    have hwpow : ‖w i‖ * (32 / (9 * f)) ^ r i ≤ maj i := by
      rw [hsplit, mul_pow]
      calc ‖w i‖ * ((1 + 4 / f) ^ r i * (32 / (9 * (f + 4))) ^ r i)
          = (‖w i‖ * (1 + 4 / f) ^ r i) * (32 / (9 * (f + 4))) ^ r i := by ring
        _ ≤ maj i * 1 := mul_le_mul (hw i) (pow_le_one₀ hq0 hq1) (pow_nonneg hq0 _) hmaj_nonneg
        _ = maj i := mul_one _
    have hstep : ‖w i‖ * ‖c i - R i‖ ≤ ‖w i‖ * (K * smallTailBudget f (r i) * Real.exp E) :=
      mul_le_mul_of_nonneg_left (htail i) (norm_nonneg _)
    rw [norm_mul]
    calc ‖w i‖ * ‖c i - R i‖
        ≤ ‖w i‖ * (K * smallTailBudget f (r i) * Real.exp E) := hstep
      _ = K * Real.exp E * ((‖w i‖ * (32 / (9 * f)) ^ r i) / ((r i).factorial : ℝ)) := by
          unfold smallTailBudget
          ring
      _ ≤ K * Real.exp E * (maj i / ((r i).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hwpow hfac.le) hKE
  -- Summability of the comparison series and of `w * R`.
  have hg : Summable (fun i => K * Real.exp E * (maj i / ((r i).factorial : ℝ))) :=
    hmaj.mul_left _
  have hd : Summable (fun i => w i * (c i - R i)) :=
    Summable.of_norm_bounded hg hbound
  have hR : Summable (fun i => w i * R i) := by
    have hfun : (fun i => w i * R i) = fun i => w i * c i - w i * (c i - R i) := by
      funext i
      ring
    rw [hfun]
    exact hc.sub hd
  refine ⟨hR, ?_⟩
  -- Norm bound.
  have hsub : ∑' i, w i * c i - ∑' i, w i * R i = ∑' i, w i * (c i - R i) := by
    rw [← hc.tsum_sub hR]
    exact tsum_congr fun i => by ring
  have hnorm : Summable (fun i => ‖w i * (c i - R i)‖) :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) hbound hg
  rw [hsub]
  calc ‖∑' i, w i * (c i - R i)‖ ≤ ∑' i, ‖w i * (c i - R i)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' i, K * Real.exp E * (maj i / ((r i).factorial : ℝ)) :=
        Summable.tsum_le_tsum hbound hnorm hg
    _ = K * (∑' i, maj i / ((r i).factorial : ℝ)) * Real.exp E := by
        rw [Summable.tsum_mul_left (K * Real.exp E) hmaj]
        ring

end Hilbert16.MixedLayers
