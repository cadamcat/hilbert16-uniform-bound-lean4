import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.EliminationCharts.TaylorWordErrors
import Hilbert16.EliminationNumerics.Basic
import Hilbert16.EliminationNumerics.MonomialTools
/-!
# Differentiated atom and generator replay on actual segments

Finite full-jet bounds on the retained transverse segment supply every
scalar remainder needed by the coordinate-word recurrence. The loss is the
word length, plus the fixed generator moderation exponent when applicable.
-/

noncomputable section

namespace Hilbert16.EliminationCharts

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {D : ℕ} {f : Space D → ℝ} {x : Space D} {r : NumericalWidth}

/-- A common finite bound for the original jets on the actual segment
controls every differentiated reverse Taylor error. The order loss is the
word length, independent of the chosen Taylor depth.
Source: `05-elimination.tex:270–282,307–314,454–470`. -/
theorem reverseTaylor_word_error_on_segment (slot : Fin D) (word : List (Fin D))
    (J T : ℕ) (hJ : word.length < J) (hTJ : T + word.length ≤ J)
    (C : ℝ) (hC : 0 ≤ C) (hw : |x slot| ≤ 1)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1,
      AnalyticAt ℝ f (coordinateLine slot x (-x slot) t))
    (hjets : ∀ l : ℕ, l ≤ J + word.length → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ l f (coordinateLine slot x (-x slot) t)‖ ≤ C) :
    |ambientJet word (reverseTaylorError slot J f) x| ≤
      (2 : ℝ) ^ word.length * (C * |x slot| ^ T) := by
  have hf0 : AnalyticAt ℝ f x := by
    simpa only [coordinateLine, zero_smul, add_zero] using hf 0 (by simp)
  have hfc : AnalyticAt ℝ f (transverseCenter slot x) := by
    simpa only [coordinateLine_to_center] using hf 1 (by simp)
  apply abs_ambientJet_reverseTaylorError_le slot word J hJ.le _ hf0 hfc
  intro v hv L hlow hhigh
  have hL : 0 < L := by omega
  have hrem := reverseTaylor_error_on_segment slot L hL C
    (fun t ht => analyticAt_ambientJet (hf t ht) v)
    (fun t ht => (norm_iteratedFDeriv_ambientJet_le (hf t ht) v L).trans
      (hjets (L + v.length) (by omega) t ht))
  change |reverseTaylor slot L (ambientJet v f) x -
    ambientJet v f (transverseCenter slot x)| ≤ _
  calc
    _ ≤ C * |x slot| ^ L / (Nat.factorial (L - 1) : ℝ) := hrem
    _ ≤ C * |x slot| ^ L := div_le_self (by positivity) (by
      exact_mod_cast Nat.factorial_pos (L - 1))
    _ ≤ C * |x slot| ^ T := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (abs_nonneg _) hw (by omega)) hC

end Hilbert16.EliminationCharts
