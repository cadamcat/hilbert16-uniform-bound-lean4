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
# The detuning disk of a cutoff-tail estimate

At a chart point `(c, 0, η)` with pole margin `δ` and no pole on the closed detuning disk of radius `‖D‖`,
every pole `z* = c + imb / l` satisfies `|z*| > ‖D‖` and `|imb + l c| ≥ δ`. On the closed disk of radius
`max (‖D‖ / 2) (δ / (4M))` the points `(c, z, η)` therefore stay in the chart domain with margin `δ / 2`.
Source: `08-mixed.tex:1024–1029` (the detuning disk) and `:1047–1050` (finite pole losses).
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Proof sketch. Fix `μ` and `l ≠ 0` with `|l| ≤ M`, and put `A := imb μ + l c`; the margin at `z` is
`‖A - l z‖`. The margin at `0` (`hmar`, with `x.2.1 = 0`) gives `δ ≤ ‖A‖`. If `‖A‖ ≤ |l| ‖Dv‖`, then
`z' := A / l` has `‖z'‖ ≤ ‖Dv‖` and `imb μ + l (c - z') = 0`, against `hpf z'`; so `|l| ‖Dv‖ < ‖A‖`.
With `1 ≤ |l| ≤ M` and `δ ≤ ‖A‖`, also `|l| δ / (2M) ≤ ‖A‖`, so `2 |l| ‖z‖ ≤ ‖A‖` on the disk (split on which
term of the `max` bounds `‖z‖`). Hence `‖A - l z‖ ≥ ‖A‖ - |l| ‖z‖ ≥ ‖A‖ / 2 ≥ δ / 2`
(`norm_sub_norm_le`, `Complex.norm_intCast`). Domain: the first, second, fourth and sixth clauses are those
of `hx`; `‖z‖ ≤ 1/4 < 1` since `‖Dv‖ / 2 ≤ 1/4` and `δ / (4M) ≤ 1/4`; `mixedChartPoleFree S M c z` follows from
the margin `δ / 2 > 0`. -/
theorem fastCutoffTail_disk_domain {S : MixedSpec} {N M : ℕ} (hM : 1 ≤ M) {R δ : ℝ} {c Dv : ℂ}
    {η : ComplexSpace S.ordinaryDimension} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hDv : ‖Dv‖ ≤ 1 / 2)
    (hx : ((c, (0 : ℂ), η) : MixedChartParameter S) ∈ mixedFastChartDomain S N M R)
    (hmar : mixedChartPoleMargin S M (c, 0, η) δ)
    (hpf : ∀ z : ℂ, ‖z‖ ≤ ‖Dv‖ → mixedChartPoleFree S M c z)
    {z : ℂ} (hz : ‖z‖ ≤ max (‖Dv‖ / 2) (δ / (4 * M))) :
    ((c, z, η) : MixedChartParameter S) ∈ mixedFastChartDomain S N M R ∧
      mixedChartPoleMargin S M (c, z, η) (δ / 2) := by
  have hMr : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
  have h4M : (0 : ℝ) < 4 * (M : ℝ) := by linarith
  have hDvq : ‖Dv‖ / 2 ≤ 1 / 4 := by linarith
  have hδM : δ / (4 * (M : ℝ)) ≤ 1 / 4 := by
    rw [div_le_iff₀ h4M]
    linarith
  have hz4 : ‖z‖ ≤ 1 / 4 := hz.trans (max_le hDvq hδM)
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
  -- On the disk, `|l| ‖z‖ ≤ ‖A‖ / 2`.
  have hdisk : ∀ μ : MixedFastIndex S, ∀ l : ℤ, l ≠ 0 → l.natAbs ≤ M →
      |(l : ℝ)| * ‖z‖ ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * c‖ / 2 := by
    intro μ l hl hlN
    have hA := hbase μ l hl hlN
    have hc := hcore μ l hl hlN
    have hl0 : 0 ≤ |(l : ℝ)| := abs_nonneg _
    have hn := norm_nonneg ((mixedChartImbalance S μ : ℂ) + (l : ℂ) * c)
    rcases le_max_iff.mp hz with h | h
    · have h' : |(l : ℝ)| * ‖z‖ ≤ |(l : ℝ)| * (‖Dv‖ / 2) :=
        mul_le_mul_of_nonneg_left h hl0
      linarith
    · have h' : |(l : ℝ)| * ‖z‖ ≤ (M : ℝ) * ‖z‖ :=
        mul_le_mul_of_nonneg_right (hlM l hlN) (norm_nonneg z)
      have h'' : (M : ℝ) * ‖z‖ ≤ (M : ℝ) * (δ / (4 * (M : ℝ))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      have h3 : (M : ℝ) * (δ / (4 * (M : ℝ))) = δ / 4 := by
        field_simp
      linarith
  -- The margin at the new point `(c, z, η)`.
  have hmarg : ∀ μ : MixedFastIndex S, ∀ l : ℤ, l ≠ 0 → l.natAbs ≤ M →
      δ / 2 ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c - z)‖ := by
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
  have hmarg_z : mixedChartPoleMargin S M (c, z, η) (δ / 2) := hmarg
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
