import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.BoundedBackgroundStability.Basic
import Hilbert16.PackageProofs.BoundedBackgroundStability.DependentDivergence
import Hilbert16.PackageProofs.BoundedBackgroundStability.FreeBoundary.Original
import Hilbert16.PackageProofs.BoundedBackgroundStability.ScalarLimits
noncomputable section

namespace Hilbert16.PackageProofs.BoundedBackgroundStability

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- The dependent/free logarithmic cut survives uniformly after the later
suffix has been processed.
Source: 02-flags.tex:232–239. -/
-- Let first be the dependent node's actual positive leading child.
-- A later free log is negligible relative to that current child by the suffix
-- ratios, or by the original saturated cut when both free inputs are fixed.
-- Subtract it from the current dependent-log limit. The positive normalized
-- gap diverges, so exponentiating its negative gives the required ratio.
theorem dependent_free_separated {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (Z : ℕ → Space m → Space m)
    (hpos : ∀ q b i, 0 < Z q b i)
    (hfree : ∀ q b l, Z q b (F.freeNode l) = A.scale q (F.freeNode l))
    (hdep : ∀ q b i, i ∉ Set.range F.freeNode →
      Real.log (Z q b i) = ∑ j, F.coefficient i j * Z q b j + b i)
    (hA : Saturated A) (M : ℝ) (i : Fin m) (hi : i ∉ Set.range F.freeNode)
    (j : Fin m) (hj : j ∈ Set.range F.freeNode) (hij : i < j)
    (hdiv : ∀ l, i < l → Tendsto (fun t : ℕ × Space m => Z t.1 t.2 l)
      (boundedBackgroundFilter m M) atTop)
    (hsep : ∀ l n, i < l → l < n →
      Tendsto (fun t : ℕ × Space m => Z t.1 t.2 n / Z t.1 t.2 l)
        (boundedBackgroundFilter m M) (𝓝 0)) :
    Tendsto (fun t : ℕ × Space m => Z t.1 t.2 j / Z t.1 t.2 i)
      (boundedBackgroundFilter m M) (𝓝 0) := by
  obtain ⟨first, hafter, hpositive, hbefore⟩ := F.leading i hi
  have hsmall : Tendsto
      (fun t : ℕ × Space m => Real.log (Z t.1 t.2 j) / Z t.1 t.2 first)
      (boundedBackgroundFilter m M) (𝓝 0) := by
    rcases lt_trichotomy first j with hlt | heq | hgt
    · exact log_ratio_zero_of_scale_ratio _ _ (fun t => hpos t.1 t.2 j)
        (hdiv j hij) (hsep first j hafter hlt)
    · subst j
      exact divergent_log_div_self (hdiv first hafter)
    · have hlead := dependent_leading_sameHeight A i hi first hafter hbefore
      have hbetween := sameHeight_between A hij.le hgt.le hlead
      have hfirst : first ∈ Set.range F.freeNode := by
        by_contra hn
        have hbad := (hA.2 first j hn hj ⟨hbetween.2.2, hbetween.2.1⟩).1
        exact lt_asymm hgt hbad
      have h := (hA.2 i j hi hj hbetween.1).2.mul
        (original_dependent_log_limit A i hi first hbefore)
      simp only [zero_mul] at h
      have hzero : Tendsto (fun q => Real.log (A.scale q j) / A.scale q first)
          atTop (𝓝 0) := by
        apply h.congr' ?_
        filter_upwards [(Real.tendsto_log_atTop.comp (A.diverges i)).eventually_gt_atTop 0]
          with q hq
        change 0 < Real.log (A.scale q i) at hq
        field_simp [hq.ne', (A.positive q first).ne']
      have hfixed : ∀ n, n ∈ Set.range F.freeNode →
          ∀ q b, Z q b n = A.scale q n := by
        intro n hn
        obtain ⟨l, rfl⟩ := hn
        exact fun q b => hfree q b l
      simp only [hfixed j hj, hfixed first hfirst]
      exact hzero.comp (background_time_tendsto m M)
  have hlog := (dependent_log_limit Z hpos hdep M i hi hdiv hsep first hafter hbefore).sub
    hsmall
  simp only [← sub_div, sub_zero] at hlog
  have hgap := divergent_of_positive_ratio (hdiv first hafter) hpositive hlog
  exact ratio_zero_of_log_gap _ _ (fun t => hpos t.1 t.2 i) (fun t => hpos t.1 t.2 j) hgap

end Hilbert16.PackageProofs.BoundedBackgroundStability
