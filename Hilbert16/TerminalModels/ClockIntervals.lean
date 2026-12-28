import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Hilbert16.TerminalModels.EndpointFlows
/-! # Normalized ranges for signed physical clocks -/

noncomputable section

namespace Hilbert16.TerminalModels

open Set

/-- A clock with a fixed nonzero velocity sign traverses its normalized
endpoint interval monotonically, for either physical orientation. -/
theorem signed_clock_interval {f v : ℝ → ℝ} {a b sign : ℝ} (hab : a < b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (v t) t)
    (hv : ∀ t ∈ Icc a b, 0 < sign * v t) :
    0 < sign * (f b - f a) ∧
      ∀ t ∈ Icc a b, (f t - f a) / (f b - f a) ∈ Icc (0 : ℝ) 1 := by
  have hcontinuous : ContinuousOn (fun t => sign * f t) (Icc a b) :=
    fun t ht => ((hf t ht).const_mul sign).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (fun t => sign * f t) (Icc a b) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) hcontinuous
      (fun t ht => ((hf t (interior_subset ht)).const_mul sign).hasDerivWithinAt)
      (fun t ht => hv t (interior_subset ht))
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hpos : 0 < sign * (f b - f a) := by
    have h := hmono ha hb hab
    nlinarith
  refine ⟨hpos, ?_⟩
  intro t ht
  have hleft := hmono.monotoneOn ha ht ht.1
  have hright := hmono.monotoneOn ht hb ht.2
  have hsign : sign ≠ 0 := by rintro rfl; simp at hpos
  have hdelta : f b - f a ≠ 0 := by intro h; simp [h] at hpos
  have hquot : (f t - f a) / (f b - f a) =
      (sign * (f t - f a)) / (sign * (f b - f a)) := by
    field_simp
  rw [hquot]
  constructor
  · apply div_nonneg _ hpos.le
    nlinarith
  · apply (div_le_one hpos).mpr
    nlinarith

#print axioms signed_clock_interval

end Hilbert16.TerminalModels
