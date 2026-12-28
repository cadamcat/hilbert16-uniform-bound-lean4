import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagSequences.Extensions
import Hilbert16.FlagSequences.HeightBounds
/-!
# Height bounds for actual logarithm insertions

The residual estimates of an exact flag insertion lower its parent's height.
Every comparison is transported along the insertion's selected subsequence.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- A height-block comparison supplies a finite initial residual-chain height.
Source: 02-flags.tex:51–71,136–143. -/
theorem heightBound_of_sameHeight {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {i j : Fin m} (h : SameHeight A i j) :
    ∃ N : ℕ, HeightBound (fun q => A.scale q i) (fun q => A.scale q j) N := by
  obtain ⟨N, hN⟩ := h.1
  exact ⟨N, 1, by norm_num, by simpa only [one_mul] using hN⟩

/-- An actual new residual of a logarithm insertion loses one positive
height, measured against the selected values of the same reference.
Source: 02-flags.tex:120–148. -/
theorem insertion_residual_height {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} {selected : Fin k} (I : LogarithmInsertion A selected)
    {T : ℕ → ℝ} {N : ℕ} (hT : Tendsto T atTop atTop)
    (hheight : HeightBound (fun q => A.sequence.scale q (F.freeNode selected)) T (N + 1))
    (j : Fin I.scaleCount) (hj : j ∉ Set.range I.oldNode) :
    HeightBound (fun q => I.flag.sequence.scale q j) (T ∘ I.subsequence) N := by
  apply (hheight.subsequence I.subsequence I.strictMono).log_step
    (fun q => A.sequence.positive (I.subsequence q) (F.freeNode selected))
    (hT.comp I.strictMono.tendsto_atTop)
  obtain ⟨C, hC, hresidual⟩ := I.residual_bound
  exact ⟨C, hC, hresidual.mono (fun q hq => hq j hj)⟩

/-- At height zero the new residual is bounded by the reference logarithm.
Source: 02-flags.tex:136–148. -/
theorem insertion_residual_log_bound {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} {selected : Fin k} (I : LogarithmInsertion A selected)
    {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (hheight : HeightBound (fun q => A.sequence.scale q (F.freeNode selected)) T 0)
    (j : Fin I.scaleCount) (hj : j ∉ Set.range I.oldNode) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in atTop,
      I.flag.sequence.scale q j ≤ C * Real.log (T (I.subsequence q)) := by
  apply (hheight.subsequence I.subsequence I.strictMono).log_step_zero
    (fun q => A.sequence.positive (I.subsequence q) (F.freeNode selected))
    (hT.comp I.strictMono.tendsto_atTop)
  obtain ⟨C, hC, hresidual⟩ := I.residual_bound
  exact ⟨C, hC, hresidual.mono (fun q hq => hq j hj)⟩

/-- The actual new residual after height zero passes the block's stopping
criterion. Its divergence comes from the constructed flag itself.
Source: 02-flags.tex:141–148. -/
theorem insertion_residual_smallLog {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} {selected : Fin k} (I : LogarithmInsertion A selected)
    {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (hheight : HeightBound (fun q => A.sequence.scale q (F.freeNode selected)) T 0)
    (j : Fin I.scaleCount) (hj : j ∉ Set.range I.oldNode) :
    SmallLog (fun q => I.flag.sequence.scale q j) (T ∘ I.subsequence) :=
  smallLog_of_log_bound (I.flag.sequence.diverges j)
    (hT.comp I.strictMono.tendsto_atTop) (insertion_residual_log_bound I hT hheight j hj)

/-- Further residual insertions preserve a stopping criterion already met by
the parent, with the original reference restricted along the actual selection.
Source: 02-flags.tex:132–148,165–177. -/
theorem insertion_residual_smallLog_of_parent {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} {selected : Fin k} (I : LogarithmInsertion A selected)
    {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (hsmall : SmallLog (fun q => A.sequence.scale q (F.freeNode selected)) T)
    (j : Fin I.scaleCount) (hj : j ∉ Set.range I.oldNode) :
    SmallLog (fun q => I.flag.sequence.scale q j) (T ∘ I.subsequence) := by
  apply (hsmall.subsequence I.subsequence I.strictMono).log_residual
    (fun q => A.sequence.positive (I.subsequence q) (F.freeNode selected))
    ((A.sequence.diverges (F.freeNode selected)).comp I.strictMono.tendsto_atTop)
    (I.flag.sequence.diverges j) (hT.comp I.strictMono.tendsto_atTop)
  obtain ⟨C, hC, hresidual⟩ := I.residual_bound
  exact ⟨C, hC, hresidual.mono (fun q hq => hq j hj)⟩

#print axioms heightBound_of_sameHeight
#print axioms insertion_residual_height
#print axioms insertion_residual_log_bound
#print axioms insertion_residual_smallLog
#print axioms insertion_residual_smallLog_of_parent

end Hilbert16.FlagSequences
