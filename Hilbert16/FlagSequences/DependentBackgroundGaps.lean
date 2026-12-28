import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.BackgroundTail
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.FlagSequences.PromotionLog
import Hilbert16.FlagSequences.SuffixAffine
import Hilbert16.FlagSequences.UniformBackgrounds
/-!
# Gaps between dependent scales under bounded backgrounds

The difference of two exact dependent logarithms is an affine expression
in later scales. Its first nonzero coefficient is positive on the original
sequence and keeps that sign on the current ordered suffix.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- Original ordered scale ratios give a divergent logarithmic gap. -/
theorem original_log_gap_divergent {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (i j : Fin m) (hij : i < j) :
    Tendsto (fun q => Real.log (A.scale q i) - Real.log (A.scale q j)) atTop atTop := by
  have h := vanishing_coordinate_log_diverges (fun q => A.scale q j / A.scale q i) true
    (A.hierarchy i j hij) (fun q => by
      simpa only [lateralSign, ite_true, one_mul] using div_pos (A.positive q j) (A.positive q i))
  apply h.congr' (Eventually.of_forall fun q => ?_)
  rw [abs_of_pos (div_pos (A.positive q j) (A.positive q i)),
    Real.log_div (A.positive q j).ne' (A.positive q i).ne', neg_sub]

/-- The gap of two dependent logarithms stays divergent uniformly once
their shared later suffix has been processed. Source: 02-flags.tex:240–247. -/
theorem tail_dependent_gap {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (V : RealBackgroundVariation A) (M : ℝ)
    (i j : Fin m) (hi : i ∉ Set.range F.freeNode) (hj : j ∉ Set.range F.freeNode)
    (hij : i < j) (T : BackgroundTail V M i) :
    Tendsto (fun t : ℕ × Space m => Real.log (V.scale t.1 t.2 i) -
      Real.log (V.scale t.1 t.2 j)) (backgroundVariationFilter m M) atTop := by
  let c : Space m := fun l => F.coefficient i l - F.coefficient j l
  let b : ℕ → ℝ := fun q => A.background q i - A.background q j
  have hb : Tendsto b atTop (𝓝 (A.backgroundLimit i - A.backgroundLimit j)) :=
    ((tendsto_pi_nhds.mp A.background_converges) i).sub
      ((tendsto_pi_nhds.mp A.background_converges) j)
  have heq : ∀ q, Real.log (A.scale q i) - Real.log (A.scale q j) =
      (∑ l, c l * A.scale q l) + b q := by
    intro q
    rw [A.exact_dependency q i hi, A.exact_dependency q j hj]
    simp only [c, b, sub_mul, Finset.sum_sub_distrib]
    ring
  obtain ⟨first, hpositive, hbefore⟩ := divergent_affine_leading (orderedOfFlag A)
    _ (original_log_gap_divergent A i j hij) c b _ hb heq
  have hafter : i < first := by
    by_contra h
    have hf : first ≤ i := le_of_not_gt h
    have hz : c first = 0 := by
      simp only [c, F.triangular i first hf, F.triangular j first (hf.trans hij.le), sub_self]
    rw [hz] at hpositive
    exact (lt_irrefl _ hpositive)
  have hbound : ∃ C : ℝ, ∀ᶠ t : ℕ × Space m in backgroundVariationFilter m M,
      |t.2 i - t.2 j| ≤ C := by
    refine ⟨2 * M, ?_⟩
    filter_upwards [background_box_eventually m M] with t ht
    have hab : |t.2 i - t.2 j| ≤ |t.2 i| + |t.2 j| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (t.2 i) 0 (t.2 j)
    exact hab.trans (by linarith [ht i, ht j])
  have hlimit := suffix_affine_limit (fun l (t : ℕ × Space m) => V.scale t.1 t.2 l)
    first (fun t => V.positive t.1 t.2 first) (T.divergent first hafter)
    (fun l hl => T.separated first l hafter hl) c hbefore
    (fun t => t.2 i - t.2 j) hbound
  have hgap := divergent_of_positive_ratio (T.divergent first hafter) hpositive hlimit
  apply hgap.congr' (Eventually.of_forall fun t => ?_)
  rw [V.dependent t.1 t.2 i hi, V.dependent t.1 t.2 j hj]
  simp only [c, sub_mul, Finset.sum_sub_distrib]
  ring

/-- Every later dependent scale remains negligible relative to the current
one, once the later suffix has been processed. -/
theorem tail_dependent_separated {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (V : RealBackgroundVariation A) (M : ℝ)
    (i j : Fin m) (hi : i ∉ Set.range F.freeNode) (hj : j ∉ Set.range F.freeNode)
    (hij : i < j) (T : BackgroundTail V M i) :
    Tendsto (fun t : ℕ × Space m => V.scale t.1 t.2 j / V.scale t.1 t.2 i)
      (backgroundVariationFilter m M) (𝓝 0) :=
  ratio_zero_of_log_gap _ _ (fun t => V.positive t.1 t.2 i) (fun t => V.positive t.1 t.2 j)
    (tail_dependent_gap A V M i j hi hj hij T)

#print axioms original_log_gap_divergent
#print axioms tail_dependent_gap
#print axioms tail_dependent_separated

end Hilbert16.FlagSequences
