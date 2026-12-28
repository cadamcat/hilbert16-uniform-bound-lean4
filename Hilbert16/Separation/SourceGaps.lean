import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.BackwardWindows
import Hilbert16.Separation.GapPersistence
/-!
Gap levels at a source point. A source whose outer logarithm has dropped by
at most `D` from a target lies at most `C D / f_p` before it, so a gap that is
large at the target stays above a fixed level at the source.
Source: §3, lines 574–616.
-/

open Set Filter Hilbert16.Blueprint

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- A gap of size at least `e^{2(1 + log T)}` at the target is at least `T` at
any source whose outer logarithm dropped by at most `D`, once that logarithm
dominates `2(N - 1) C₀² D (1 + log T)^{N-1}`. -/
theorem source_gap_ge_of_drop (geometry : AngularGeometry P) {p c l : Fin m} (hcl : c < l)
    {N : ℕ} (hN : geometry.polylogPower ≤ N) (hN2 : 2 ≤ N) {ua uz T C0 D : ℝ}
    (hT1 : 1 ≤ T) (hC : geometry.constant ≤ C0) (hD0 : 0 ≤ D)
    (hua : geometry.commonStart < ua) (huz : geometry.commonStart < uz)
    (hdrop : P.referenceLog p ua - P.referenceLog p uz ≤ D)
    (hfz : 2 * ((N : ℝ) - 1) * C0 ^ 2 * D * (1 + Real.log T) ^ (N - 1) < P.referenceLog p uz)
    (hga : Real.exp (2 * (1 + Real.log T)) ≤ P.referenceLog c ua - P.referenceLog l ua) :
    T ≤ P.referenceLog c uz - P.referenceLog l uz := by
  have hgC := geometry.constant_positive
  have hC0 : 0 < C0 := hgC.trans_le hC
  set LT := 1 + Real.log T with hLT
  have hLT1 : 1 ≤ LT := by have := Real.log_nonneg hT1; linarith
  have hTexp : T ≤ Real.exp (2 * LT) := by
    have h1 : T ≤ Real.exp (Real.log T) := (Real.exp_log (by linarith)).ge
    exact h1.trans (Real.exp_le_exp.mpr (by linarith [Real.log_nonneg hT1]))
  rcases le_or_gt ua uz with hfwd | hbwd
  · rcases eq_or_lt_of_le hfwd with h | h
    · rw [← h]; linarith
    · have := (gap_strictMonoOn geometry hcl) hua (hua.trans h) h
      simp only at this
      linarith
  · apply gap_ge_of_window geometry hcl N hN (by omega) huz hbwd.le hT1 _ (by linarith)
    have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hN0 : 0 ≤ (N : ℝ) - 1 := by linarith
    have hLTpow : 0 < LT ^ (N - 1) := by positivity
    have hterm0 : 0 ≤ 2 * ((N : ℝ) - 1) * C0 ^ 2 * D * LT ^ (N - 1) := by positivity
    have hfz0 : 0 < P.referenceLog p uz := by linarith
    have hwin : ua - uz ≤ geometry.constant * D / P.referenceLog p uz := by
      have h := referenceLog_sub_ge geometry p huz hbwd.le
      rw [le_div_iff₀ hfz0]
      have h2 : P.referenceLog p uz / geometry.constant * (ua - uz) ≤ D := by linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hgC] at h2
      linarith
    have hgaplog : 2 * LT ≤ 1 + Real.log (P.referenceLog c ua - P.referenceLog l ua) := by
      have := Real.log_le_log (Real.exp_pos _) hga
      rw [Real.log_exp] at this
      linarith
    set Lg := 1 + Real.log (P.referenceLog c ua - P.referenceLog l ua) with hLg
    have hpowLg : 2 * LT ^ (N - 1) ≤ Lg ^ (N - 1) := by
      have hpos : 1 ≤ N - 1 := by omega
      have h1 : (2 * LT) ^ (N - 1) ≤ Lg ^ (N - 1) := pow_le_pow_left₀ (by linarith) hgaplog _
      have h2 : 2 * LT ^ (N - 1) ≤ (2 * LT) ^ (N - 1) := by
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc (2:ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (N - 1) := pow_le_pow_right₀ (by norm_num) hpos
      linarith
    have hterm1 : 1 / Lg ^ (N - 1) ≤ 1 / (2 * LT ^ (N - 1)) :=
      one_div_le_one_div_of_le (by positivity) hpowLg
    have hterm2 : ((N : ℝ) - 1) * geometry.constant * (ua - uz) < 1 / (2 * LT ^ (N - 1)) := by
      have h1 : ((N : ℝ) - 1) * geometry.constant * (ua - uz) ≤
          ((N : ℝ) - 1) * C0 * (C0 * D / P.referenceLog p uz) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hC hN0) _ (by linarith)
          (mul_nonneg hN0 hC0.le)
        exact hwin.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC hD0) hfz0.le)
      have h2 : ((N : ℝ) - 1) * C0 * (C0 * D / P.referenceLog p uz) < 1 / (2 * LT ^ (N - 1)) := by
        rw [lt_div_iff₀ (by positivity)]
        have heq : ((N : ℝ) - 1) * C0 * (C0 * D / P.referenceLog p uz) * (2 * LT ^ (N - 1)) =
            (2 * ((N : ℝ) - 1) * C0 ^ 2 * D * LT ^ (N - 1)) / P.referenceLog p uz := by
          field_simp
        rw [heq, div_lt_one hfz0]
        exact hfz
      linarith
    have hsplit : 1 / LT ^ (N - 1) = 1 / (2 * LT ^ (N - 1)) + 1 / (2 * LT ^ (N - 1)) := by
      field_simp; ring
    change 1 / Lg ^ (N - 1) + ((N : ℝ) - 1) * geometry.constant * (ua - uz) <
      1 / (1 + Real.log T) ^ (N - 1)
    rw [← hLT, hsplit]
    linarith

end Hilbert16.Separation

#print axioms Hilbert16.Separation.source_gap_ge_of_drop
