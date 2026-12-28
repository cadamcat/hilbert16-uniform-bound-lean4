import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.EngineCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.Pending.ComparableNegativeLength
import Hilbert16.PowerAnnuli.SwapBase
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
/-!
# Comparable ratios of the power-swap annulus

In the comparable range `δ ≤ |k| T / U ≤ 1/δ` put `z = U/(|k|T)`; then
`z_{log T} = sgn(k) F - z`. For `k < 0` the right side is at most `-1/2`, so
comparable subarcs have logarithmic length at most `2/δ` and are short
passages. For `k > 0` the right side has one simple root near `z = 1`:
subarcs of bounded logarithmic length are short passages, and longer ones
enter the damped root chart after a fixed trim length.
Source: 10-terminal.tex:404-416.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Hilbert16.Blueprint 
open Hilbert16.TerminalAnnuli hiding LiteralChartPresentation

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Comparable end ratios lie in `[R⁻¹, R]` for `R = max δ δ⁻¹`. -/
theorem comparable_ratio_bounds {δ r s : ℝ} (hδ : 0 < δ) (h : comparableClass δ r s) :
    (max δ δ⁻¹)⁻¹ ≤ r ∧ r ≤ max δ δ⁻¹ ∧ (max δ δ⁻¹)⁻¹ ≤ s ∧ s ≤ max δ δ⁻¹ := by
  obtain ⟨h1, h2⟩ := h
  have hR : (max δ δ⁻¹)⁻¹ ≤ δ := by
    rw [inv_le_comm₀ (lt_max_of_lt_left hδ) hδ]
    exact le_max_right _ _
  have hδ' : 1 / δ ≤ max δ δ⁻¹ := by rw [one_div]; exact le_max_right _ _
  refine ⟨le_trans hR (le_trans h1 (min_le_left _ _)),
    le_trans (le_trans (le_max_left _ _) h2) hδ',
    le_trans hR (le_trans h1 (min_le_right _ _)),
    le_trans (le_trans (le_max_right _ _) h2) hδ'⟩

/-- For time power one and state power zero the coefficient is `k T / U`, of
absolute value the ratio. -/
theorem abs_coefAt_swap {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusData P ε)
    (hm : N.statePower = 0) (V : PolynomialVectorField) (z : Plane)
    (hx : Fin.append (A.parameter V) (planeCoordinates z) ∈ P.region) :
    |coefAt N V z| = ratioAt N V z := by
  have hT := P.positive_clock _ hx
  have hU := N.positive_state _ hx
  unfold coefAt ratioAt swapRatio clockAt stateAt
  rw [hm, append_castAdd_param]
  simp only [zero_sub, zpow_neg_one, abs_mul, abs_inv, abs_of_pos hT, abs_of_pos hU]
  ring

/-- The state ratio in terms of the clock ratio and the end ratios. -/
theorem state_ratio_swap {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusData P ε)
    (V : PolynomialVectorField) (z w : Plane)
    (hz : Fin.append (A.parameter V) (planeCoordinates z) ∈ P.region)
    (hw : Fin.append (A.parameter V) (planeCoordinates w) ∈ P.region) :
    stateAt P V w / stateAt P V z =
      (clockAt P V w / clockAt P V z) * (ratioAt N V z / ratioAt N V w) := by
  have hTz := P.positive_clock _ hz
  have hUz := N.positive_state _ hz
  have hTw := P.positive_clock _ hw
  have hUw := N.positive_state _ hw
  have hk : N.amplitude (A.parameter V) ≠ 0 := by
    have := N.amplitude_nonzero _ hz
    rwa [append_castAdd_param] at this
  have hka := abs_pos.mpr hk
  unfold ratioAt swapRatio clockAt stateAt at *
  rw [append_castAdd_param, append_castAdd_param]
  field_simp

/-- A comparable subarc of bounded logarithmic length is a short passage. -/
theorem comparable_short {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusData P ε)
    (hm : N.statePower = 0) {δ Λ : ℝ} (hδ : 0 < δ)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (hs : ScalarSubarc P V curve start finish)
    (hcl : comparableClass δ (ratioAt N V (curve start)) (ratioAt N V (curve finish)))
    (hlen : logLength P V curve start finish ≤ Λ) :
    ShortClass N Λ (max δ δ⁻¹) (max δ δ⁻¹ ^ 2 * Real.exp Λ) V curve start finish := by
  have hx := hs.admissible start (Set.left_mem_Icc.mpr hs.ordered.le)
  have hy := hs.admissible finish (Set.right_mem_Icc.mpr hs.ordered.le)
  obtain ⟨b1, b2, b3, b4⟩ := comparable_ratio_bounds hδ hcl
  set R := max δ δ⁻¹ with hRd
  have hR0 : 0 < R := lt_max_of_lt_left hδ
  have hTs : 0 < clockAt P V (curve start) := P.positive_clock _ hx
  have hTf : 0 < clockAt P V (curve finish) := P.positive_clock _ hy
  have hrs : 0 < ratioAt N V (curve start) := lt_of_lt_of_le (inv_pos.mpr hR0) b1
  have hrf : 0 < ratioAt N V (curve finish) := lt_of_lt_of_le (inv_pos.mpr hR0) b3
  have hratio := state_ratio_swap N V (curve start) (curve finish) hx hy
  have hT : |Real.log (clockAt P V (curve finish) / clockAt P V (curve start))| ≤ Λ := by
    rw [Real.log_div hTf.ne' hTs.ne']; exact hlen
  have hTu : clockAt P V (curve finish) / clockAt P V (curve start) ≤ Real.exp Λ := by
    have h := (abs_le.mp hT).2
    rw [← Real.exp_le_exp, Real.exp_log (div_pos hTf hTs)] at h
    exact h
  have hTl : (Real.exp Λ)⁻¹ ≤ clockAt P V (curve finish) / clockAt P V (curve start) := by
    have h := (abs_le.mp hT).1
    rw [← Real.exp_le_exp, Real.exp_log (div_pos hTf hTs), Real.exp_neg] at h
    exact h
  have hq1 : ratioAt N V (curve start) / ratioAt N V (curve finish) ≤ R ^ 2 := by
    rw [div_le_iff₀ hrf]
    calc ratioAt N V (curve start) ≤ R := b2
      _ = R ^ 2 * R⁻¹ := by field_simp
      _ ≤ R ^ 2 * ratioAt N V (curve finish) := by gcongr
  have hq2 : (R ^ 2)⁻¹ ≤ ratioAt N V (curve start) / ratioAt N V (curve finish) := by
    rw [le_div_iff₀ hrf]
    calc (R ^ 2)⁻¹ * ratioAt N V (curve finish) ≤ (R ^ 2)⁻¹ * R := by gcongr
      _ = R⁻¹ := by field_simp
      _ ≤ ratioAt N V (curve start) := b1
  have hq0 : 0 < ratioAt N V (curve start) / ratioAt N V (curve finish) := div_pos hrs hrf
  refine ⟨hlen, ?_, ?_, ?_, ?_⟩
  · rw [abs_coefAt_swap N hm V _ hx]; exact b2
  · rw [abs_coefAt_swap N hm V _ hy]; exact b4
  · rw [hratio, mul_inv]
    have he : 0 < Real.exp Λ := Real.exp_pos _
    calc (R ^ 2)⁻¹ * (Real.exp Λ)⁻¹ = (Real.exp Λ)⁻¹ * (R ^ 2)⁻¹ := by ring
      _ ≤ _ := mul_le_mul hTl hq2 (by positivity) (le_trans (by positivity) hTl)
  · rw [hratio]
    calc _ ≤ Real.exp Λ * R ^ 2 := mul_le_mul hTu hq1 hq0.le (Real.exp_pos _).le
      _ = R ^ 2 * Real.exp Λ := by ring

end Hilbert16.PowerAnnuli
