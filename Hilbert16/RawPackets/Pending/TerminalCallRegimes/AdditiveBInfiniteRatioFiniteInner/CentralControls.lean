import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ReanchoredTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ReanchoringProfiles
/-! # Small independent controls on a fixed central fraction

The fraction is fixed before the endpoint cut. A bounded old inner clock
allows the cut to make the negative slow powers and logarithmic correction
small, while the fraction controls the positive slow powers.
Source: 06-additive.tex:146–168; 10-terminal.tex:973–1029;
11-counting.tex:734–767.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- One fixed fraction and all sufficiently large fixed cuts make the
independent signed slow amplitudes and action correction small. -/
theorem central_controls_small (A : SlowProfileList) (M B ε threshold : ℝ)
    (hM : 0 < M) (hB : 0 < B) (hε : 0 < ε) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      ∀ q Q δ v R : ℝ, ∀ χ : Space A.count,
        0 < q → q ≤ M → |δ| ≤ B → ‖χ‖ ≤ B →
        (4 / 5 : ℝ) * T ≤ v → 0 < R / Q → R / Q ≤ 2 / (k : ℝ) →
        threshold < v ∧ |δ * q / v| < ε ∧
          ‖reanchoredSlow A q Q v R χ‖ < ε := by
  have hpos : ∀ᶠ k : ℕ in atTop, ∀ i : Fin A.count, ¬ A.exponent i < 0 →
      B * (2 / (k : ℝ)) ^ (A.exponent i : ℝ) < ε := by
    apply eventually_all.mpr
    intro i
    by_cases hi : A.exponent i < 0
    · exact Eventually.of_forall fun _ hh => False.elim (hh hi)
    · have hr : 0 < (A.exponent i : ℝ) := by
        exact_mod_cast lt_of_le_of_ne (le_of_not_gt hi) (Ne.symm (A.nonzero i))
      have hd : Tendsto (fun k : ℕ => 2 / (k : ℝ)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hh : Tendsto (fun k : ℕ => B * (2 / (k : ℝ)) ^ (A.exponent i : ℝ))
          atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (hd.rpow_const_nhds_zero hr)
      filter_upwards [hh.eventually (gt_mem_nhds hε)] with k hk _
      exact hk
  obtain ⟨k, hk, hkpos⟩ := ((eventually_ge_atTop 2).and hpos).exists
  have hbase : Tendsto (fun T : ℝ => (4 / 5 : ℝ) * T / M) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num)).atTop_div_const hM
  have hneg : ∀ᶠ T : ℝ in atTop, ∀ i : Fin A.count, A.exponent i < 0 →
      B * ((4 / 5 : ℝ) * T / M) ^ (A.exponent i : ℝ) < ε := by
    apply eventually_all.mpr
    intro i
    by_cases hi : A.exponent i < 0
    · have hr : 0 < -(A.exponent i : ℝ) := by exact_mod_cast neg_pos.mpr hi
      have hh : Tendsto (fun T : ℝ => B * ((4 / 5 : ℝ) * T / M) ^ (A.exponent i : ℝ))
          atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop hr).comp hbase)
      filter_upwards [hh.eventually (gt_mem_nhds hε)] with T hT _
      exact hT
    · exact Eventually.of_forall fun _ hh => False.elim (hi hh)
  have hdelta : Tendsto (fun T : ℝ => B * M / ((4 / 5 : ℝ) * T))
      atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    (hneg.and (hdelta.eventually (gt_mem_nhds hε)))
  let T₀ := max T₁ (max 1 (5 * (threshold + 1) / 4))
  refine ⟨k, hk, T₀, ?_, ?_⟩
  · exact zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_right _ _))
  intro T hT q Q δ v R χ hq hqM hδ hχ hv hR hRk
  have hTpos : 0 < T := zero_lt_one.trans_le
    (((le_max_left _ _).trans (le_max_right _ _)).trans hT)
  have hvpos : 0 < v := (mul_pos (by norm_num) hTpos).trans_le hv
  have hTlarge := hT₁ T ((le_max_left _ _).trans hT)
  have hTthr : 5 * (threshold + 1) / 4 ≤ T :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  refine ⟨by linarith only [hv, hTthr], ?_, ?_⟩
  · rw [abs_div, abs_mul, abs_of_pos hq, abs_of_pos hvpos]
    calc
      |δ| * q / v ≤ B * M / ((4 / 5 : ℝ) * T) :=
        div_le_div₀ (mul_nonneg hB.le hM.le)
          (mul_le_mul hδ hqM hq.le hB.le) (mul_pos (by norm_num) hTpos) hv
      _ < ε := hTlarge.2
  · apply (pi_norm_lt_iff hε).mpr
    intro i
    have hχi : |χ i| ≤ B := (norm_le_pi_norm χ i).trans hχ
    have hvq : 0 < v / q := div_pos hvpos hq
    have hvqbound : (4 / 5 : ℝ) * T / M ≤ v / q :=
      div_le_div₀ hvpos.le hv hq hqM
    change |χ i * Real.rpow (if A.exponent i < 0 then v / q else R / Q)
      (A.exponent i : ℝ)| < ε
    have hbpos : 0 < (if A.exponent i < 0 then v / q else R / Q) := by
      split_ifs <;> assumption
    simp only [Real.rpow_eq_pow]
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hbpos (A.exponent i : ℝ))]
    by_cases hi : A.exponent i < 0
    · rw [if_pos hi]
      calc
        _ ≤ B * ((4 / 5 : ℝ) * T / M) ^ (A.exponent i : ℝ) :=
          mul_le_mul hχi (Real.rpow_le_rpow_of_nonpos
            (div_pos (mul_pos (by norm_num) hTpos) hM) hvqbound
            (by exact_mod_cast hi.le)) (Real.rpow_nonneg hvq.le _) hB.le
        _ < ε := hTlarge.1 i hi
    · rw [if_neg hi]
      calc
        _ ≤ B * (2 / (k : ℝ)) ^ (A.exponent i : ℝ) :=
          mul_le_mul hχi (Real.rpow_le_rpow hR.le hRk
            (by exact_mod_cast le_of_not_gt hi)) (Real.rpow_nonneg hR.le _) hB.le
        _ < ε := hkpos i hi

end Hilbert16.RawPackets.AdditiveBActionNormalization
