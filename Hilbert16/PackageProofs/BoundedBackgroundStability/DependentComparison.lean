import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.BoundedBackgroundStability.Basic
import Hilbert16.PackageProofs.BoundedBackgroundStability.DependentDivergence
import Hilbert16.PackageProofs.BoundedBackgroundStability.ScalarLimits
noncomputable section

namespace Hilbert16.PackageProofs.BoundedBackgroundStability

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- The gap between two dependent nodes retains its positive leading term
once their common later suffix has been processed.
Source: 02-flags.tex:240–247. -/
-- Subtract the two exact logarithmic equations on the original sequence.
-- Its divergent log gap forces a nonzero positive first coefficient.
-- Apply the affine suffix limit to the same coefficient difference at the
-- current backgrounds; the bounded remainder vanishes after normalization.
-- The resulting divergent current log gap makes the current ratio tend to zero.
theorem dependent_separated {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (Z : ℕ → Space m → Space m)
    (hpos : ∀ q b i, 0 < Z q b i)
    (hfree : ∀ q b l, Z q b (F.freeNode l) = A.scale q (F.freeNode l))
    (hdep : ∀ q b i, i ∉ Set.range F.freeNode →
      Real.log (Z q b i) = ∑ j, F.coefficient i j * Z q b j + b i)
    (M : ℝ) (i j : Fin m) (hi : i ∉ Set.range F.freeNode)
    (hj : j ∉ Set.range F.freeNode) (hij : i < j)
    (hdiv : ∀ l, i < l → Tendsto (fun t : ℕ × Space m => Z t.1 t.2 l)
      (boundedBackgroundFilter m M) atTop)
    (hsep : ∀ l n, i < l → l < n →
      Tendsto (fun t : ℕ × Space m => Z t.1 t.2 n / Z t.1 t.2 l)
        (boundedBackgroundFilter m M) (𝓝 0)) :
    Tendsto (fun t : ℕ × Space m => Z t.1 t.2 j / Z t.1 t.2 i)
      (boundedBackgroundFilter m M) (𝓝 0) := by
  classical
  let c : Fin m → ℝ := fun l => F.coefficient i l - F.coefficient j l
  let r : ℕ → ℝ := fun q => A.background q i - A.background q j
  let L : ℝ := A.backgroundLimit i - A.backgroundLimit j
  have hr : Tendsto r atTop (𝓝 L) := by
    dsimp [r, L]
    exact ((tendsto_pi_nhds.mp A.background_converges) i).sub
      ((tendsto_pi_nhds.mp A.background_converges) j)
  have hratio : Tendsto (fun q => A.scale q j / A.scale q i) atTop (𝓝 0) :=
    A.hierarchy i j hij
  have hratioPos : Tendsto (fun q => A.scale q j / A.scale q i)
      atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨hratio, Eventually.of_forall fun q =>
      div_pos (A.positive q j) (A.positive q i)⟩
  have hlogratio : Tendsto (fun q => Real.log (A.scale q j / A.scale q i)) atTop atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hratioPos
  have hgapA : Tendsto (fun q => Real.log (A.scale q i) - Real.log (A.scale q j))
      atTop atTop := by
    have h := tendsto_neg_atBot_atTop.comp hlogratio
    apply h.congr' (Eventually.of_forall fun q => ?_)
    change -(Real.log (A.scale q j / A.scale q i)) = _
    rw [Real.log_div (A.positive q j).ne' (A.positive q i).ne']
    ring
  have heqA : ∀ q, Real.log (A.scale q i) - Real.log (A.scale q j) =
      (∑ l, c l * A.scale q l) + r q := by
    intro q
    rw [A.exact_dependency q i hi, A.exact_dependency q j hj]
    simp only [c, r, sub_mul, Finset.sum_sub_distrib]
    ring
  have hclose : ∀ᶠ q in atTop, |r q - L| < 1 := by
    have h := hr.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => L) atTop (𝓝 L))
    have habs : Tendsto (fun q => |r q - L|) atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero] using h.abs
    exact habs.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hboundA : ∃ C : ℝ, ∀ᶠ q in atTop, |r q| ≤ C := by
    refine ⟨|L| + 1, ?_⟩
    filter_upwards [hclose] with q hq
    have htriangle : |r q| ≤ |r q - L| + |L| := by
      calc
        |r q| = |(r q - L) + L| := by congr 1 <;> ring
        _ ≤ |r q - L| + |L| := abs_add_le _ _
    linarith
  have hnonzero : ∃ l : Fin m, c l ≠ 0 := by
    by_contra h
    have hc : ∀ l : Fin m, c l = 0 := by
      simpa only [not_exists, not_not] using h
    have heq : (fun q => Real.log (A.scale q i) - Real.log (A.scale q j)) = r := by
      funext q
      rw [heqA q]
      simp [hc]
    rw [heq] at hgapA
    obtain ⟨q, hq, hq'⟩ := ((hgapA.eventually_gt_atTop (L + 1)).and
      (hr.eventually (Iio_mem_nhds (by linarith : L < L + 1)))).exists
    linarith
  let support : Finset (Fin m) := Finset.univ.filter fun l => c l ≠ 0
  have hsupport : support.Nonempty := by
    obtain ⟨l, hl⟩ := hnonzero
    exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩⟩
  let first : Fin m := support.min' hsupport
  have hfirst : c first ≠ 0 :=
    (Finset.mem_filter.mp (support.min'_mem hsupport)).2
  have hbefore : ∀ l : Fin m, l < first → c l = 0 := by
    intro l hl
    by_contra hc
    have hmem : l ∈ support := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hc⟩
    exact (not_le_of_gt hl) (support.min'_le l hmem)
  have hlimitA : Tendsto
      (fun q => (Real.log (A.scale q i) - Real.log (A.scale q j)) / A.scale q first)
      atTop (𝓝 (c first)) := by
    have h := suffix_affine_limit (fun l (q : ℕ) => A.scale q l) first
      (fun q => A.positive q first) (A.diverges first)
      (fun l hl => A.hierarchy first l hl) c hbefore r hboundA
    apply h.congr' (Eventually.of_forall fun q => ?_)
    rw [heqA q]
  have hquotPositive : ∀ᶠ q in atTop,
      0 < (Real.log (A.scale q i) - Real.log (A.scale q j)) / A.scale q first := by
    filter_upwards [hgapA.eventually_gt_atTop 0] with q hq
    exact div_pos hq (A.positive q first)
  have hcpositive : 0 < c first := by
    by_contra hc
    have hcneg : c first < 0 := lt_of_le_of_ne (le_of_not_gt hc) hfirst
    have hquotNegative := hlimitA.eventually (Iio_mem_nhds hcneg)
    obtain ⟨q, hq, hq'⟩ := (hquotPositive.and hquotNegative).exists
    linarith
  have hafter : i < first := by
    by_contra h
    have hf : first ≤ i := le_of_not_gt h
    have hz : c first = 0 := by
      simp only [c, F.triangular i first hf,
        F.triangular j first (hf.trans hij.le), sub_self]
    rw [hz] at hcpositive
    exact (lt_irrefl _ hcpositive)
  have hboundCurrent : ∃ C : ℝ, ∀ᶠ t : ℕ × Space m in boundedBackgroundFilter m M,
      |t.2 i - t.2 j| ≤ C := by
    refine ⟨2 * M, ?_⟩
    filter_upwards [background_box_eventually m M] with t ht
    have hab : |t.2 i - t.2 j| ≤ |t.2 i| + |t.2 j| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (t.2 i) 0 (t.2 j)
    exact hab.trans (by linarith [ht i, ht j])
  have hlimitCurrent := suffix_affine_limit
    (fun l (t : ℕ × Space m) => Z t.1 t.2 l) first
    (fun t => hpos t.1 t.2 first) (hdiv first hafter)
    (fun l hl => hsep first l hafter hl) c hbefore
    (fun t => t.2 i - t.2 j) hboundCurrent
  have hgapCurrent : Tendsto
      (fun t : ℕ × Space m => Real.log (Z t.1 t.2 i) - Real.log (Z t.1 t.2 j))
      (boundedBackgroundFilter m M) atTop := by
    have h := divergent_of_positive_ratio (hdiv first hafter) hcpositive hlimitCurrent
    apply h.congr' (Eventually.of_forall fun t => ?_)
    rw [hdep t.1 t.2 i hi, hdep t.1 t.2 j hj]
    simp only [c, sub_mul, Finset.sum_sub_distrib]
    ring
  exact ratio_zero_of_log_gap _ _ (fun t => hpos t.1 t.2 i)
    (fun t => hpos t.1 t.2 j) hgapCurrent

end Hilbert16.PackageProofs.BoundedBackgroundStability
