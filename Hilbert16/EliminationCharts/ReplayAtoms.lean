import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
/-!
# Actual packet atoms in finite replay

Every named ambient derivative word inherits the bounds of the original
packet atom. Its finite reverse Taylor error is estimated on the retained
comparison region, including the whole segment to the transverse center.
-/

noncomputable section

namespace Hilbert16.EliminationCharts

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {D : ℕ} {r : NumericalWidth}

/-- Every full jet of an ambient coordinate word is bounded by the full
jet of the original function at the same point, with the word length added
to the order. Source: `05-elimination.tex:270–282,307–312`. -/
theorem norm_iteratedFDeriv_ambientJet_le {f : Space D → ℝ} {x : Space D}
    (hf : AnalyticAt ℝ f x) (word : List (Fin D)) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (ambientJet word f) x‖ ≤
      ‖iteratedFDeriv ℝ (j + word.length) f x‖ := by
  induction word generalizing j with
  | nil => simp [ambientJet]
  | cons i word ih =>
    have he : ‖(Pi.single i 1 : Space D)‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).2
      intro k
      by_cases hk : k = i <;> simp [hk]
    have hfd := (analyticAt_ambientJet hf word).fderiv
    calc
      _ ≤ ‖(Pi.single i 1 : Space D)‖ *
          ‖iteratedFDeriv ℝ j (fderiv ℝ (ambientJet word f)) x‖ :=
        norm_iteratedFDeriv_clm_apply_const (N := ⊤) hfd.contDiffAt (by simp)
      _ ≤ 1 * ‖iteratedFDeriv ℝ j (fderiv ℝ (ambientJet word f)) x‖ := by gcongr
      _ = ‖iteratedFDeriv ℝ (j + 1) (ambientJet word f) x‖ := by
        rw [one_mul, norm_iteratedFDeriv_fderiv]
      _ ≤ ‖iteratedFDeriv ℝ ((j + 1) + word.length) f x‖ := ih (j + 1)
      _ = ‖iteratedFDeriv ℝ (j + (i :: word).length) f x‖ := by
        rw [show (j + 1) + word.length = j + (i :: word).length by
          simp only [List.length_cons]
          omega]

end Hilbert16.EliminationCharts
