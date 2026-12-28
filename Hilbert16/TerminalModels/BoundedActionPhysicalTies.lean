import Hilbert16.TerminalModels.AdditiveActionCoordinate
import Hilbert16.TerminalModels.BoundedActionInverse
import Hilbert16.TerminalModels.BoundedActionProfiles
import Hilbert16.TerminalModels.BoundedActionRoot
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Recovery of the physical bounded-action coordinate and endpoint profiles -/

noncomputable section

namespace Hilbert16.TerminalModels

/-- Any positive solution in the admitted branch is the SAME independent
canonical analytic inverse. Source: 10-terminal.tex:333–347. -/
theorem boundedActionCoordinate_recovers (p : ℝ × ℝ) (y : ℝ)
    (hp : p ∈ boundedActionDomain) (hy : (1 / 2 : ℝ) < y)
    (heq : y + p.1 * Real.log y = p.2) : boundedActionCoordinate p = y := by
  have hypos : 0 < y := lt_trans (by norm_num) hy
  have hloglower : -Real.log 2 < Real.log y := by
    apply Real.exp_lt_exp.mp
    rwa [exp_neg_log_two, Real.exp_log hypos]
  have hspec := boundedLogActionRoot_spec p.1 p.2 hp.1 hp.2
  have hlogeq : boundedLogAction p.1 (Real.log y) = p.2 := by
    simpa only [boundedLogAction, Real.exp_log hypos] using heq
  have hsame : boundedLogActionRoot p.1 p.2 = Real.log y :=
    (strictMonoOn_boundedLogAction p.1 hp.1).injOn hspec.1 hloglower
      (hspec.2.trans hlogeq.symm)
  simp only [boundedActionCoordinate, boundedActionLogCoordinate, hsame, Real.exp_log hypos]

/-- The independent normalized family equals the actual physical ratio on
the physical action graph. Endpoints and the total action length are
retained in this identity. Source: 10-terminal.tex:333–346. -/
theorem boundedActionTime_physical (q gamma w S : ℝ) (hq : 0 < q) (hqw : q ≤ w)
    (hd : |gamma / q| < 1 / 4) (hS : S ≠ 0) :
    boundedActionTime (gamma / q, S / q) ((additiveAction q gamma w - q) / S) = w / q := by
  have hd' : |gamma| / q < 1 / 4 := by
    simpa only [abs_div, abs_of_pos hq] using hd
  have hgamma : |gamma| ≤ q / 2 := by
    have h := (div_lt_iff₀ hq).mp hd'
    linarith only [h, hq]
  have hlength := additive_action_length_bounds q gamma w hq hqw hgamma
  have hnonneg : 0 ≤ additiveAction q gamma w - q := by
    nlinarith only [hlength.1, hqw]
  have htarget : (3 / 4 : ℝ) < 1 + (S / q) * ((additiveAction q gamma w - q) / S) := by
    have he : (S / q) * ((additiveAction q gamma w - q) / S) =
        (additiveAction q gamma w - q) / q := by
      field_simp [hq.ne', hS]
    rw [he]
    have hn := div_nonneg hnonneg hq.le
    linarith only [hn]
  have hy : (1 / 2 : ℝ) < w / q := by
    have h : (1 : ℝ) ≤ w / q := (le_div_iff₀ hq).mpr (by simpa only [one_mul] using hqw)
    linarith only [h]
  apply boundedActionCoordinate_recovers _ (w / q) ⟨hd, htarget⟩ hy
  exact additive_action_normalization q gamma w S hq.ne' hS

theorem boundedActionStartProfile_physical (q gamma w S r : ℝ) (hq : 0 < q)
    (hqw : q ≤ w) (hd : |gamma / q| < 1 / 4) (hS : S ≠ 0) :
    boundedActionStartProfile r ((gamma / q, S / q), (additiveAction q gamma w - q) / S) =
      (w / q) ^ r := by
  dsimp only [boundedActionStartProfile]
  rw [boundedActionTime_physical q gamma w S hq hqw hd hS]

theorem boundedActionEndProfile_physical (q gamma w S r : ℝ) (hq : 0 < q)
    (hqw : q ≤ w) (hd : |gamma / q| < 1 / 4) (hS : 0 < S) :
    boundedActionEndProfile r ((gamma / q, S / q), (additiveAction q gamma w - q) / S) =
      (w / (q + S)) ^ r := by
  dsimp only [boundedActionEndProfile]
  rw [boundedActionTime_physical q gamma w S hq hqw hd hS.ne']
  congr 1
  have hden : 1 + S / q ≠ 0 := (add_pos (by norm_num) (div_pos hS hq)).ne'
  field_simp [hq.ne', (add_pos hq hS).ne', hden]
  <;> ring

#print axioms boundedActionTime_physical
#print axioms boundedActionEndProfile_physical

end Hilbert16.TerminalModels
