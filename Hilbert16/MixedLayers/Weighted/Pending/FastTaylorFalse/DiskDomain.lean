import Mathlib.Tactic.Linarith
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleMargin
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastPreChartData
noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Pole-margin estimate on a scalar disk for a pole-free damping family. A separated ratio
at `c` and the pole-free disk of radius `D₀` give a margin `δ/8` at every point of the enlarged
disk, after the ratio moves by at most `δ/(8M)`. The forbidden point `(imb + l*c)/l` of each
pole-free clause lies outside the disk, so `‖imb + l*c‖ > |l|*D₀`. -/
private theorem fastTaylorFalse_margin_shift (S : MixedSpec) (M : ℕ) (hM : 1 ≤ M)
    (c c' : ℂ) (D₀ δ : ℝ) (hδ : 0 < δ)
    (hsep : mixedChartPoleMargin S M (c, 0, complexify S.parameterCenter) δ)
    (hfree : ∀ z : ℂ, ‖z‖ ≤ D₀ → mixedChartPoleFree S M c z)
    (hmove : ‖c' - c‖ ≤ δ / (8 * (M : ℝ))) :
    ∀ (z : ℂ) (η : ComplexSpace S.ordinaryDimension),
      ‖z‖ ≤ D₀ / 2 + δ / (4 * (M : ℝ)) →
      mixedChartPoleMargin S M (c', z, η) (δ / 8) := by
  intro z η hz μ l hl hlM
  change δ / 8 ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c' - z)‖
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
  have hLM : (l.natAbs : ℝ) ≤ M := by exact_mod_cast hlM
  have hLnn : (0 : ℝ) ≤ l.natAbs := Nat.cast_nonneg _
  have hLpos : (0 : ℝ) < l.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hl
  have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  have hnl : ‖(l : ℂ)‖ = (l.natAbs : ℝ) := by
    rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]
    simp
  have hA1 : δ ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * c‖ := by
    have h : δ ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c - 0)‖ := hsep μ l hl hlM
    rwa [sub_zero] at h
  have hA2 : (l.natAbs : ℝ) * D₀ < ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * c‖ := by
    by_contra hcon
    have hcon' := not_lt.mp hcon
    have hnz0 : ‖((mixedChartImbalance S μ : ℂ) + (l : ℂ) * c) / (l : ℂ)‖ ≤ D₀ := by
      rw [norm_div, hnl, div_le_iff₀ hLpos]
      linarith
    apply hfree _ hnz0 μ l hl hlM
    have hq : (l : ℂ) * (((mixedChartImbalance S μ : ℂ) + (l : ℂ) * c) / (l : ℂ))
        = (mixedChartImbalance S μ : ℂ) + (l : ℂ) * c := by
      field_simp
    linear_combination -hq
  have hmoveL : (l.natAbs : ℝ) * ‖c' - c‖ ≤ δ / 8 := by
    have hδ8 : 0 ≤ δ / (8 * (M : ℝ)) := div_nonneg hδ.le (by positivity)
    calc (l.natAbs : ℝ) * ‖c' - c‖ ≤ (l.natAbs : ℝ) * (δ / (8 * (M : ℝ))) :=
          mul_le_mul_of_nonneg_left hmove hLnn
      _ ≤ (M : ℝ) * (δ / (8 * (M : ℝ))) := mul_le_mul_of_nonneg_right hLM hδ8
      _ = δ / 8 := by field_simp
  have hzL : (l.natAbs : ℝ) * ‖z‖ ≤ (l.natAbs : ℝ) * D₀ / 2 + δ / 4 := by
    have hδ4 : 0 ≤ δ / (4 * (M : ℝ)) := div_nonneg hδ.le (by positivity)
    have h1 : (l.natAbs : ℝ) * ‖z‖ ≤ (l.natAbs : ℝ) * (D₀ / 2 + δ / (4 * (M : ℝ))) :=
      mul_le_mul_of_nonneg_left hz hLnn
    have h2 : (l.natAbs : ℝ) * (δ / (4 * (M : ℝ))) ≤ δ / 4 := by
      calc (l.natAbs : ℝ) * (δ / (4 * (M : ℝ))) ≤ (M : ℝ) * (δ / (4 * (M : ℝ))) :=
            mul_le_mul_of_nonneg_right hLM hδ4
        _ = δ / 4 := by field_simp
    have h3 : (l.natAbs : ℝ) * (D₀ / 2 + δ / (4 * (M : ℝ)))
        = (l.natAbs : ℝ) * D₀ / 2 + (l.natAbs : ℝ) * (δ / (4 * (M : ℝ))) := by ring
    linarith
  have hkey : ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * c‖ ≤
      ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c' - z)‖ + ‖(l : ℂ) * (c' - c)‖
        + ‖(l : ℂ) * z‖ := by
    have t1 := norm_add_le ((mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c' - z)
      - (l : ℂ) * (c' - c)) ((l : ℂ) * z)
    have t2 := norm_sub_le ((mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c' - z))
      ((l : ℂ) * (c' - c))
    have hid : (mixedChartImbalance S μ : ℂ) + (l : ℂ) * c
        = ((mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c' - z) - (l : ℂ) * (c' - c))
          + (l : ℂ) * z := by ring
    rw [hid]
    linarith
  have n1 : ‖(l : ℂ) * (c' - c)‖ = (l.natAbs : ℝ) * ‖c' - c‖ := by rw [norm_mul, hnl]
  have n2 : ‖(l : ℂ) * z‖ = (l.natAbs : ℝ) * ‖z‖ := by rw [norm_mul, hnl]
  linarith

/-- The enlarged detuning disk remains in the scalar chart domain after a small ratio perturbation.
The movement is at most `1/8`, while `‖c‖ ≥ 96*(N+1)` and `Re c ≥ -‖c‖/3` leave strict
margins for `64*(N+1)` and `Re c' > -‖c'‖/2`. The disk radius is below `1/16+1/4 < 1`.
Use `fastTaylorFalse_poleMargin_disk` at `z` and at zero; its positive margin proves both
pole-free clauses. The parameter bound is already a hypothesis.
Source: `08-mixed.tex:553–570,646–675,1024–1032`. -/
theorem fastTaylorFalse_disk_domain (S : MixedSpec) (N M : ℕ) (hM : 1 ≤ M)
    (c c' : ℂ) (D₀ δ R : ℝ) (hD : 0 ≤ D₀) (hDsmall : D₀ ≤ 1 / 8)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hcut : 96 * ((N : ℝ) + 1) ≤ ‖c‖) (hsector : -‖c‖ / 3 ≤ c.re)
    (hsep : mixedChartPoleMargin S M (c, 0, complexify S.parameterCenter) δ)
    (hfree : ∀ z : ℂ, ‖z‖ ≤ D₀ → mixedChartPoleFree S M c z)
    (hmove : ‖c' - c‖ ≤ δ / (8 * (M : ℝ)))
    (η : ComplexSpace S.ordinaryDimension) (hη : ‖η - complexify S.parameterCenter‖ < R) :
    ∀ z : ℂ, ‖z‖ < D₀ / 2 + δ / (4 * (M : ℝ)) →
      (c', z, η) ∈ mixedFastChartDomain S N M R ∧
        mixedChartPoleMargin S M (c', z, η) (δ / 8) := by
  intro z hz
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hmargin := fastTaylorFalse_margin_shift S M hM c c' D₀ δ hδ hsep hfree hmove
  have hmz : mixedChartPoleMargin S M (c', z, η) (δ / 8) := hmargin z η hz.le
  have hm0 : mixedChartPoleMargin S M (c', 0, η) (δ / 8) := by
    apply hmargin 0 η
    rw [norm_zero]
    have : 0 ≤ δ / (4 * (M : ℝ)) := div_nonneg hδ.le (by positivity)
    linarith
  have hsmall : ‖c' - c‖ ≤ 1 / 8 := by
    refine hmove.trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hsmallz : δ / (4 * (M : ℝ)) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hnorm_lower : ‖c‖ - 1 / 8 ≤ ‖c'‖ := by
    have := norm_sub_norm_le c c'
    rw [norm_sub_rev] at this
    linarith
  have hre := abs_le.mp (Complex.abs_re_le_norm (c' - c))
  rw [Complex.sub_re] at hre
  refine ⟨?_, hmz⟩
  refine ⟨?_, ?_, ?_, hη, ?_, ?_⟩
  · show 64 * ((N : ℝ) + 1) < ‖c'‖
    linarith
  · show -‖c'‖ / 2 < c'.re
    linarith [hre.1]
  · show ‖z‖ < 1
    linarith
  · intro μ l hl hlM h
    have h' : (mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c' - z) = 0 := h
    have h2 := hmz μ l hl hlM
    change δ / 8 ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c' - z)‖ at h2
    rw [h', norm_zero] at h2
    linarith
  · intro μ l hl hlM h
    have h' : (mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c' - 0) = 0 := h
    have h2 := hm0 μ l hl hlM
    change δ / 8 ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c' - 0)‖ at h2
    rw [h', norm_zero] at h2
    linarith

end Hilbert16.MixedLayers
