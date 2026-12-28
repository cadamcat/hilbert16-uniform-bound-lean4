import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Elimination.FiniteFormulas.ReplayBasis
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationNumerics.Basic
import Hilbert16.EliminationNumerics.MonomialTools
/-!
# Current generators along transverse replay segments

The actual logarithmic derivative bounds control the segment to the center.
Thus the generator stays comparable to its current value before any relative
Taylor correction or inversion is performed.
-/

noncomputable section

namespace Hilbert16.EliminationCharts

open Set Filter Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {D : ℕ} {r : NumericalWidth}

/-- Logarithmic changes use the current independent generator on the whole
retained transverse segment. Source: `05-elimination.tex:284–305`. -/
theorem generator_segment_log_change (B : ReplayBasis D r) (i : Fin B.generatorCount) :
    ∃ (K : ℝ) (N : ℕ), 0 < K ∧ ∀ᶠ q in atTop, ∀ x ∈ B.region q,
      |Real.log (B.generator i q (transverseCenter B.slot x)) -
        Real.log (B.generator i q x)| ≤
          K * ((1 + |Real.log (r.value q)|) ^ N * r.value q) := by
  obtain ⟨C, N, hC, hjet⟩ := B.generator_log_jets i 1
  refine ⟨C * B.transverseConstant, N, mul_pos hC B.transverseConstant_positive, ?_⟩
  filter_upwards [hjet, B.generator_room i] with q hq hroom x hx
  let center := transverseCenter B.slot x
  let v := x - center
  let path : ℝ → Space D := fun t => center + t • v
  have hpath_mem : ∀ t ∈ Icc (0 : ℝ) 1, path t ∈ B.region q := by
    intro t ht
    have heq : path t = Function.update x B.slot (t * x B.slot) := by
      ext j
      by_cases hj : j = B.slot
      · subst hj
        simp [path, v, center, transverseCenter, smul_eq_mul]
      · simp [path, v, center, transverseCenter, hj, smul_eq_mul]
    rw [heq]
    exact B.transverse_stable q x hx t ht
  have hv : ‖v‖ ≤ |x B.slot| := by
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j => ?_
    by_cases hj : j = B.slot
    · subst hj
      simp [v, center, transverseCenter, Real.norm_eq_abs]
    · simp [v, center, transverseCenter, hj]
  have hpath : ∀ t, HasDerivAt path v t := by
    intro t
    simpa only [path, id_eq, one_smul] using
      (((hasDerivAt_id t).smul_const v).const_add center)
  let f : ℝ → ℝ := fun t => Real.log (B.generator i q (path t))
  let df : ℝ → ℝ := fun t =>
    fderiv ℝ (fun y => Real.log (B.generator i q y)) (path t) v
  have hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (df t) t := by
    intro t ht
    have hy := hpath_mem t ht
    have hdiff := ((B.generator_analytic i q _ (hroom hy)).differentiableAt).log
      (ne_of_gt (B.generator_positive i q _ hy))
    exact hdiff.hasFDerivAt.comp_hasDerivAt t (hpath t)
  have hdf : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖df t‖ ≤ C * (1 + |Real.log (r.value q)|) ^ N * ‖v‖ := by
    intro t ht
    have h := hq _ (hpath_mem t (Ico_subset_Icc_self ht))
    rw [norm_iteratedFDeriv_one] at h
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hf t ht).hasDerivWithinAt) hdf
  have hlog : |Real.log (B.generator i q (transverseCenter B.slot x)) -
      Real.log (B.generator i q x)| ≤
        C * (1 + |Real.log (r.value q)|) ^ N * ‖v‖ := by
    simpa [f, path, v, center, Real.norm_eq_abs, abs_sub_comm] using h
  calc
    _ ≤ C * (1 + |Real.log (r.value q)|) ^ N * ‖v‖ := hlog
    _ ≤ C * (1 + |Real.log (r.value q)|) ^ N * (B.transverseConstant * r.value q) := by
      apply mul_le_mul_of_nonneg_left (hv.trans (B.thickness q x hx))
      positivity
    _ = (C * B.transverseConstant) *
        ((1 + |Real.log (r.value q)|) ^ N * r.value q) := by ring

/-- Center and current generator values are uniformly comparable on the
actual region. Source: `05-elimination.tex:284–305`. -/
theorem generator_center_comparable (B : ReplayBasis D r) (i : Fin B.generatorCount) :
    ∀ᶠ q in atTop, ∀ x ∈ B.region q,
      1 / 2 ≤ B.generator i q (transverseCenter B.slot x) / B.generator i q x ∧
        B.generator i q (transverseCenter B.slot x) / B.generator i q x ≤ 2 := by
  obtain ⟨K, N, _, hchange⟩ := generator_segment_log_change B i
  have hsmall := EliminationNumerics.eventually_logLoss_mul_pow_le
    r.tends_zero r.positive N 1 le_rfl K (1 / 4) (by norm_num)
  filter_upwards [hchange, hsmall] with q hq hs x hx
  have hc := B.transverse_stable q x hx 0 (by simp)
  have hc' : transverseCenter B.slot x ∈ B.region q := by
    simpa only [zero_mul, transverseCenter] using hc
  have hpos := B.generator_positive i q x hx
  have hposc := B.generator_positive i q _ hc'
  have hlog : |Real.log (B.generator i q (transverseCenter B.slot x)) -
      Real.log (B.generator i q x)| ≤ 1 / 4 := by
    exact (hq x hx).trans (by simpa only [pow_one] using hs)
  have heq : Real.exp (Real.log (B.generator i q (transverseCenter B.slot x)) -
      Real.log (B.generator i q x)) =
        B.generator i q (transverseCenter B.slot x) / B.generator i q x := by
    rw [Real.exp_sub, Real.exp_log hposc, Real.exp_log hpos]
  rw [← heq]
  exact EliminationNumerics.exp_mem_half_two hlog

/-- The same finite denominator power bounds the actual center generator.
Source: `05-elimination.tex:284–305`. -/
theorem generator_center_moderate (B : ReplayBasis D r) (i : Fin B.generatorCount) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ᶠ q in atTop, ∀ x ∈ B.region q,
      r.value q ^ N / C ≤ B.generator i q (transverseCenter B.slot x) ∧
        B.generator i q (transverseCenter B.slot x) ≤ C * (r.value q ^ N)⁻¹ := by
  obtain ⟨C, N, hC, hmoderate⟩ := B.generator_moderate i
  refine ⟨C, N, hC, ?_⟩
  filter_upwards [hmoderate] with q hq x hx
  apply hq
  have h := B.transverse_stable q x hx 0 (by simp)
  simpa only [zero_mul, transverseCenter] using h

#print axioms generator_segment_log_change
#print axioms generator_center_comparable
#print axioms generator_center_moderate

end Hilbert16.EliminationCharts
