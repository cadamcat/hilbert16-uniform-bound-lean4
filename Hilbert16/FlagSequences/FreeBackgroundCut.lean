import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.BackgroundTail
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.FlagSequences.HeightBlockOrder
import Hilbert16.FlagSequences.SuffixAffine
import Hilbert16.FlagSequences.UniformBackgrounds
import Hilbert16.Separation.HeightBlocks
/-!
# Dependent and free boundaries under bounded backgrounds

A leading child belongs to its parent's original height block. Saturation
makes any relevant earlier free logarithm negligible relative to a fixed
free leading child; all other comparisons use the processed later suffix.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- An actual dependent relation puts its leading child in the same height
block, using the original exact logarithm and ordered scales. -/
theorem dependent_leading_sameHeight {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (i : Fin m) (hi : i ∉ Set.range F.freeNode)
    (first : Fin m) (hafter : i < first) (hbefore : ∀ j, j < first → F.coefficient i j = 0) :
    SameHeight A i first := by
  have hlog := (original_dependent_log_limit A i hi first hbefore).eventually
    (gt_mem_nhds (lt_add_one (F.coefficient i first)))
  have hexp : Tendsto (fun q => Real.exp (A.scale q first) / A.scale q first) atTop atTop := by
    simpa only [Function.comp_def, pow_one] using
      (Real.tendsto_exp_div_pow_atTop 1).comp (A.diverges first)
  constructor
  · refine ⟨2, ?_⟩
    filter_upwards [hlog, hexp.eventually_ge_atTop (F.coefficient i first + 1)] with q hq he
    have hlogbound := (div_lt_iff₀ (A.positive q first)).mp hq
    have hexpbound := (le_div_iff₀ (A.positive q first)).mp he
    change A.scale q i ≤ Real.exp (Real.exp (A.scale q first))
    calc
      A.scale q i = Real.exp (Real.log (A.scale q i)) := (Real.exp_log (A.positive q i)).symm
      _ ≤ Real.exp (Real.exp (A.scale q first)) := Real.exp_le_exp.mpr (by linarith)
  · exact ⟨0, (orderedOfFlag A).eventually_le_of_le hafter.le⟩

/-- The original saturated logarithmic cut transfers uniformly when both
the compared free node and the leading child are fixed free inputs. -/
theorem fixed_free_log_negligible {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (V : RealBackgroundVariation A) (hA : Saturated A)
    (i : Fin m) (hi : i ∉ Set.range F.freeNode) (first : Fin m)
    (hfirst : first ∈ Set.range F.freeNode) (hbefore : ∀ l, l < first → F.coefficient i l = 0)
    (j : Fin m) (hj : j ∈ Set.range F.freeNode) (hclass : SameHeight A i j) (M : ℝ) :
    Tendsto (fun t : ℕ × Space m => Real.log (V.scale t.1 t.2 j) / V.scale t.1 t.2 first)
      (backgroundVariationFilter m M) (𝓝 0) := by
  have h := (hA.2 i j hi hj hclass).2.mul (original_dependent_log_limit A i hi first hbefore)
  simp only [zero_mul] at h
  have hzero : Tendsto (fun q => Real.log (A.scale q j) / A.scale q first) atTop (𝓝 0) := by
    apply h.congr' ?_
    filter_upwards [(Real.tendsto_log_atTop.comp (A.diverges i)).eventually_gt_atTop 0] with q hq
    change 0 < Real.log (A.scale q i) at hq
    field_simp [hq.ne', (A.positive q first).ne']
  simp only [variation_free_value V j hj, variation_free_value V first hfirst]
  exact hzero.comp (background_time_tendsto m M)

/-- Every later free logarithm is negligible relative to the current
leading child in a saturated flag. Source: 02-flags.tex:232–239. -/
theorem tail_free_log_negligible {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (V : RealBackgroundVariation A) (hA : Saturated A)
    (M : ℝ) (i : Fin m) (hi : i ∉ Set.range F.freeNode) (T : BackgroundTail V M i)
    (first : Fin m) (hafter : i < first) (hbefore : ∀ l, l < first → F.coefficient i l = 0)
    (j : Fin m) (hj : j ∈ Set.range F.freeNode) (hij : i < j) :
    Tendsto (fun t : ℕ × Space m => Real.log (V.scale t.1 t.2 j) / V.scale t.1 t.2 first)
      (backgroundVariationFilter m M) (𝓝 0) := by
  rcases lt_trichotomy first j with hlt | heq | hgt
  · exact log_ratio_zero_of_scale_ratio _ _ (fun t => V.positive t.1 t.2 j)
      (T.divergent j hij) (T.separated first j hafter hlt)
  · subst j
    exact divergent_log_div_self (T.divergent first hafter)
  · have hlead := dependent_leading_sameHeight A i hi first hafter hbefore
    have hbetween := sameHeight_between A hij.le hgt.le hlead
    have hfirst : first ∈ Set.range F.freeNode := by
      by_contra hn
      have hbad := (hA.2 first j hn hj ⟨hbetween.2.2, hbetween.2.1⟩).1
      exact lt_asymm hgt hbad
    exact fixed_free_log_negligible A V hA i hi first hfirst hbefore j hj hbetween.1 M

/-- The dependent/free logarithmic boundary survives uniformly in the
current backgrounds once the later suffix has been processed. -/
theorem tail_free_separated {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (V : RealBackgroundVariation A) (hA : Saturated A)
    (M : ℝ) (i : Fin m) (hi : i ∉ Set.range F.freeNode) (T : BackgroundTail V M i)
    (j : Fin m) (hj : j ∈ Set.range F.freeNode) (hij : i < j) :
    Tendsto (fun t : ℕ × Space m => V.scale t.1 t.2 j / V.scale t.1 t.2 i)
      (backgroundVariationFilter m M) (𝓝 0) := by
  obtain ⟨first, hafter, hpositive, hbefore⟩ := F.leading i hi
  have hlog := (tail_dependent_log_limit V M i hi T first hafter hbefore).sub
    (tail_free_log_negligible A V hA M i hi T first hafter hbefore j hj hij)
  simp only [← sub_div, sub_zero] at hlog
  have hgap := divergent_of_positive_ratio (T.divergent first hafter) hpositive hlog
  exact ratio_zero_of_log_gap _ _ (fun t => V.positive t.1 t.2 i) (fun t => V.positive t.1 t.2 j) hgap

#print axioms dependent_leading_sameHeight
#print axioms fixed_free_log_negligible
#print axioms tail_free_log_negligible
#print axioms tail_free_separated

end Hilbert16.FlagSequences
