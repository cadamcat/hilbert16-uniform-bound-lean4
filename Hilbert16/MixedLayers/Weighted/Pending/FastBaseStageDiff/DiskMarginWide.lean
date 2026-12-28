import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleMargin
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# A wider detuning disk with a quarter of the pole margin

At a chart point `(c, 0, η)` with pole margin `δ` and no pole on the closed detuning disk of radius `‖D‖`, the points
`(c, z, η)` with `‖z‖ ≤ max (3 ‖D‖ / 4) (δ / (4M))` stay in the chart domain with margin `δ / 4`.
Source: `08-mixed.tex:1024–1029` (the detuning disk) and `:1047–1050` (finite pole losses).
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Copy `fastCutoffTail_disk_domain` (Weighted/Pending/FastChargeCutoffTail/DiskMargin.lean) with the
constants changed. Fix `μ`, `l ≠ 0`, `|l| ≤ M`, `A := imb μ + l c`; `δ ≤ ‖A‖` (`hmar` at `z = 0`) and `|l| ‖D‖ < ‖A‖`
(else `z' := A / l` contradicts `hpf`). On the disk: if `‖z‖ ≤ 3‖D‖/4` then `|l| ‖z‖ ≤ (3/4) |l| ‖D‖ ≤ (3/4) ‖A‖`; if
`‖z‖ ≤ δ / (4M)` then `|l| ‖z‖ ≤ δ / 4 ≤ ‖A‖ / 4`. Either way `‖A - l z‖ ≥ ‖A‖ / 4 ≥ δ / 4`. Domain: the clauses of `hx` except
`‖z‖ < 1` (`‖z‖ ≤ max (3/8) (1/4) < 1`) and `mixedChartPoleFree S M c z` (from the margin `δ / 4 > 0`). -/
/-- On the closed detuning disk of radius `max (3 ‖D‖ / 4) (δ / (4M))` the chart points keep the domain and a quarter of
the pole margin. -/
theorem fastStageDiff_disk_domain {S : MixedSpec} {N M : ℕ} (hM : 1 ≤ M) {R δ : ℝ} {c Dv : ℂ}
    {η : ComplexSpace S.ordinaryDimension} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hDv : ‖Dv‖ ≤ 1 / 2)
    (hx : ((c, (0 : ℂ), η) : MixedChartParameter S) ∈ mixedFastChartDomain S N M R)
    (hmar : mixedChartPoleMargin S M (c, 0, η) δ)
    (hpf : ∀ z : ℂ, ‖z‖ ≤ ‖Dv‖ → mixedChartPoleFree S M c z)
    {z : ℂ} (hz : ‖z‖ ≤ max (3 * ‖Dv‖ / 4) (δ / (4 * M))) :
    ((c, z, η) : MixedChartParameter S) ∈ mixedFastChartDomain S N M R ∧
      mixedChartPoleMargin S M (c, z, η) (δ / 4) := by
  have hMr : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
  have h4M : (0 : ℝ) < 4 * (M : ℝ) := by linarith
  have hDvq : 3 * ‖Dv‖ / 4 ≤ 3 / 8 := by nlinarith [hDv]
  have hδM : δ / (4 * (M : ℝ)) ≤ 1 / 4 := by
    rw [div_le_iff₀ h4M]
    nlinarith [hδ1, hMr]
  have hz4 : ‖z‖ ≤ 3 / 8 := hz.trans (max_le hDvq (by linarith [hδM]))
  have hlM : ∀ l : ℤ, l.natAbs ≤ M → |(l : ℝ)| ≤ (M : ℝ) := by
    intro l hl
    have h1 : |l| ≤ (M : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hl
    have h2 : ((|l| : ℤ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1
    rwa [Int.cast_abs] at h2
  -- The margin at the base point `(c, 0, η)`.
  have hbase : ∀ μ : MixedFastIndex S, ∀ l : ℤ, l ≠ 0 → l.natAbs ≤ M →
      δ ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * c‖ := by
    intro μ l hl hlN
    have h0 : δ ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c - 0)‖ := hmar μ l hl hlN
    rwa [sub_zero] at h0
  -- The pole-free hypothesis at `A / l` forces `|l| ‖Dv‖ < ‖A‖`.
  have hcore : ∀ μ : MixedFastIndex S, ∀ l : ℤ, l ≠ 0 → l.natAbs ≤ M →
      |(l : ℝ)| * ‖Dv‖ < ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * c‖ := by
    intro μ l hl hlN
    by_contra hcon
    rw [not_lt] at hcon
    have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast hl
    have hlpos : (0 : ℝ) < |(l : ℝ)| := abs_pos.mpr (by exact_mod_cast hl)
    have hnorm : ‖((mixedChartImbalance S μ : ℂ) + (l : ℂ) * c) / (l : ℂ)‖ ≤ ‖Dv‖ := by
      rw [norm_div, Complex.norm_intCast, div_le_iff₀ hlpos]
      linarith
    have hA : (l : ℂ) * (((mixedChartImbalance S μ : ℂ) + (l : ℂ) * c) / (l : ℂ))
        = (mixedChartImbalance S μ : ℂ) + (l : ℂ) * c := by
      field_simp
    apply hpf _ hnorm μ l hl hlN
    linear_combination (-1 : ℂ) * hA
  -- On the disk, `|l| ‖z‖ ≤ 3 ‖A‖ / 4`.
  have hdisk : ∀ μ : MixedFastIndex S, ∀ l : ℤ, l ≠ 0 → l.natAbs ≤ M →
      |(l : ℝ)| * ‖z‖ ≤ 3 * ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * c‖ / 4 := by
    intro μ l hl hlN
    have hA := hbase μ l hl hlN
    have hc := hcore μ l hl hlN
    have hl0 : 0 ≤ |(l : ℝ)| := abs_nonneg _
    rcases le_max_iff.mp hz with h | h
    · have h' : |(l : ℝ)| * ‖z‖ ≤ |(l : ℝ)| * (3 * ‖Dv‖ / 4) :=
        mul_le_mul_of_nonneg_left h hl0
      nlinarith [hc]
    · have h' : |(l : ℝ)| * ‖z‖ ≤ (M : ℝ) * ‖z‖ :=
        mul_le_mul_of_nonneg_right (hlM l hlN) (norm_nonneg z)
      have h'' : (M : ℝ) * ‖z‖ ≤ (M : ℝ) * (δ / (4 * (M : ℝ))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      have h3 : (M : ℝ) * (δ / (4 * (M : ℝ))) = δ / 4 := by
        field_simp
      nlinarith [hA]
  -- The margin at the new point `(c, z, η)`.
  have hmarg : ∀ μ : MixedFastIndex S, ∀ l : ℤ, l ≠ 0 → l.natAbs ≤ M →
      δ / 4 ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c - z)‖ := by
    intro μ l hl hlN
    have hA := hbase μ l hl hlN
    have hd := hdisk μ l hl hlN
    have hsub := norm_sub_norm_le ((mixedChartImbalance S μ : ℂ) + (l : ℂ) * c) ((l : ℂ) * z)
    have hnl : ‖(l : ℂ) * z‖ = |(l : ℝ)| * ‖z‖ := by
      rw [norm_mul, Complex.norm_intCast]
    have heq : (mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c - z)
        = (mixedChartImbalance S μ : ℂ) + (l : ℂ) * c - (l : ℂ) * z := by ring
    rw [heq]
    rw [hnl] at hsub
    linarith
  have hmarg_z : mixedChartPoleMargin S M (c, z, η) (δ / 4) := hmarg
  refine ⟨?_, hmarg_z⟩
  rw [mixedFastChartDomain, Set.mem_ofPred_eq] at hx ⊢
  obtain ⟨h1, h2, -, h4, -, h6⟩ := hx
  refine ⟨h1, h2, ?_, h4, ?_, h6⟩
  · show ‖z‖ < 1
    linarith
  · show mixedChartPoleFree S M c z
    intro μ l hl hlN h0
    have h7 := hmarg μ l hl hlN
    rw [h0, norm_zero] at h7
    linarith

end Hilbert16.MixedLayers
