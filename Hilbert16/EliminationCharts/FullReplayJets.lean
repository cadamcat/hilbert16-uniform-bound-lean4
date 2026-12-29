import Hilbert16.EliminationCharts.ReplayWordJets
/-!
# Full derivative norms for actual Taylor replay

Coordinate words evaluate the actual multilinear derivatives on coordinate
vectors. Finite basis expansion converts their estimates into operator norm
bounds, with a dimension factor independent of Taylor depth.
-/

noncomputable section

namespace Hilbert16.EliminationCharts

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {D : ℕ} {f : Space D → ℝ} {x : Space D} {r : NumericalWidth}

/-- Every actual coordinate word evaluates the full derivative on its
coordinate vectors, before any center substitution.
Source: `05-elimination.tex:270–282,307–314`. -/
theorem ambientJet_ofFn (hf : AnalyticAt ℝ f x) (m : ℕ) (b : Fin m → Fin D) :
    ambientJet (List.ofFn b) f x =
      iteratedFDeriv ℝ m f x (fun k => Pi.single (b k) 1) := by
  induction m generalizing x with
  | zero => simp [ambientJet]
  | succ m ih =>
    have heq : ambientJet (List.ofFn (fun k : Fin m => b k.succ)) f =ᶠ[𝓝 x]
        fun y => iteratedFDeriv ℝ m f y (fun k => Pi.single (b k.succ) 1) := by
      filter_upwards [hf.eventually_analyticAt] with y hy
      exact ih hy _
    have hj : AnalyticAt ℝ (iteratedFDeriv ℝ m f) x :=
      (show AnalyticOnNhd ℝ f {y | AnalyticAt ℝ f y} from fun _ hy => hy).iteratedFDeriv m x hf
    simp only [List.ofFn_succ, ambientJet]
    rw [heq.fderiv_eq, fderiv_continuousMultilinear_apply_const_apply hj.differentiableAt]
    rfl

/-- A finite coordinate-basis bound controls the full multilinear norm.
The formula includes zero-dimensional and order-zero cases. -/
theorem norm_multilinear_le_coordinates (m : ℕ)
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin m => Space D) ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ b : Fin m → Fin D, |M (fun k => Pi.single (b k) 1)| ≤ C) :
    ‖M‖ ≤ (D : ℝ) ^ m * C := by
  classical
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  have hv (k : Fin m) : (∑ i : Fin D, v k i • (Pi.single i 1 : Space D)) = v k := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul]
  have heq : M v = ∑ b : Fin m → Fin D,
      (∏ k, v k (b k)) • M (fun k => Pi.single (b k) 1) := by
    calc
      M v = M (fun k => ∑ i : Fin D, v k i • (Pi.single i 1 : Space D)) := by
        simp only [hv]
      _ = ∑ b : Fin m → Fin D,
          M (fun k => v k (b k) • (Pi.single (b k) 1 : Space D)) := M.map_sum _
      _ = _ := Finset.sum_congr rfl (fun b _ => M.map_smul_univ _ _)
  rw [heq]
  calc
    _ ≤ ∑ b : Fin m → Fin D,
        ‖(∏ k, v k (b k)) • M (fun k => Pi.single (b k) 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _b : Fin m → Fin D, (∏ k, ‖v k‖) * C := by
      apply Finset.sum_le_sum
      intro b hb
      rw [norm_smul, norm_prod]
      apply mul_le_mul
      · apply Finset.prod_le_prod₀ (fun k _ => norm_nonneg _)
        intro k hk
        exact norm_le_pi_norm (v k) (b k)
      · simpa only [Real.norm_eq_abs] using hbound b
      · exact norm_nonneg _
      · exact Finset.prod_nonneg fun k _ => norm_nonneg _
    _ = ((D : ℝ) ^ m * C) * ∏ k, ‖v k‖ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]
      ring

/-- A uniform bound for all coordinate words controls the full derivative
norm of the same actual function at the same point. -/
theorem norm_iteratedFDeriv_le_words (hf : AnalyticAt ℝ f x) (m : ℕ)
    (C : ℝ) (hC : 0 ≤ C)
    (hwords : ∀ word : List (Fin D), word.length = m → |ambientJet word f x| ≤ C) :
    ‖iteratedFDeriv ℝ m f x‖ ≤ (D : ℝ) ^ m * C := by
  apply norm_multilinear_le_coordinates m _ C hC
  intro b
  rw [← ambientJet_ofFn hf m b]
  exact hwords (List.ofFn b) List.length_ofFn

/-- Actual finite jets on the retained segment control the full operator
norm of the differentiated error, with a fixed dimension/order factor.
Source: `05-elimination.tex:270–282,307–314,454–470`. -/
theorem reverseTaylor_full_error_on_segment (slot : Fin D) (m J T : ℕ)
    (hJ : m < J) (hTJ : T + m ≤ J) (C : ℝ) (hC : 0 ≤ C) (hw : |x slot| ≤ 1)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1,
      AnalyticAt ℝ f (coordinateLine slot x (-x slot) t))
    (hjets : ∀ l : ℕ, l ≤ J + m → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ l f (coordinateLine slot x (-x slot) t)‖ ≤ C) :
    ‖iteratedFDeriv ℝ m (reverseTaylorError slot J f) x‖ ≤
      (D : ℝ) ^ m * ((2 : ℝ) ^ m * (C * |x slot| ^ T)) := by
  have hf0 : AnalyticAt ℝ f x := by
    simpa only [coordinateLine, zero_smul, add_zero] using hf 0 (by simp)
  have hfc : AnalyticAt ℝ f (transverseCenter slot x) := by
    simpa only [coordinateLine_to_center] using hf 1 (by simp)
  apply norm_iteratedFDeriv_le_words (analyticAt_reverseTaylorError slot J hf0 hfc)
    m _ (by positivity)
  intro word hword
  have h := reverseTaylor_word_error_on_segment slot word J T (by omega) (by omega)
    C hC hw hf (by simpa only [hword] using hjets)
  simpa only [hword] using h

end Hilbert16.EliminationCharts
