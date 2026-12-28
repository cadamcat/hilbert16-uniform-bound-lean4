import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Pending.BinPartition
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightSupport
/-!
# Facts on the dyadic partition of unity
-/

noncomputable section

namespace Hilbert16.MixedLayers

private theorem contDiffAt_log_of_pos {n : ℕ∞} {t : ℝ} (ht : 0 < t) :
    ContDiffAt ℝ n Real.log t := by
  apply Real.expPartialHomeomorph.contDiffAt_symm_deriv (f₀' := t) ht.ne' (by simpa)
  · convert! Real.hasDerivAt_exp (Real.log t)
    rw [Real.exp_log ht]
  · exact analyticAt_rexp.contDiffAt

private theorem contDiffOn_log_Ioi :
    ContDiffOn ℝ (⊤ : ℕ∞) Real.log (Set.Ioi 0) := by
  intro t ht
  exact (contDiffAt_log_of_pos (Set.mem_Ioi.mp ht)).contDiffWithinAt

/- Proof sketch. On `Ioi 0`, `Real.log` is smooth as the inverse of `Real.exp`, whose derivative is
nonzero. Thus `logb 2` is smooth there; affine operations and composition with
`Real.smoothTransition.contDiff` give the result. -/
/-- Source: `08-mixed.tex:1138–1225`; smooth partitions: `:1216–1222`. -/
theorem contDiffOn_binWeight (p : ℤ) : ContDiffOn ℝ (⊤ : ℕ∞) (binWeight p) (Set.Ioi 0) := by
  have hlog : ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.logb 2 t) (Set.Ioi 0) := by
    change ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.log t / Real.log 2) (Set.Ioi 0)
    exact contDiffOn_log_Ioi.div_const (Real.log 2)
  have harg : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun t : ℝ => Real.logb 2 t - (p : ℝ)) (Set.Ioi 0) := by
    exact hlog.sub contDiffOn_const
  have harg_shift : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun t : ℝ => Real.logb 2 t - (p : ℝ) + 1) (Set.Ioi 0) := by
    exact harg.add contDiffOn_const
  have hfirst : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun t : ℝ => Real.smoothTransition (Real.logb 2 t - (p : ℝ) + 1)) (Set.Ioi 0) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).fun_comp_contDiffOn harg_shift
  have hsecond : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun t : ℝ => Real.smoothTransition (Real.logb 2 t - (p : ℝ))) (Set.Ioi 0) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).fun_comp_contDiffOn harg
  unfold binWeight binBump
  exact hfirst.sub hsecond


end Hilbert16.MixedLayers
