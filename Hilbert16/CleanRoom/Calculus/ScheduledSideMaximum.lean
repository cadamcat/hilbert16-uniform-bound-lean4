import Hilbert16.CleanRoom.Calculus.ScheduledWedgeGrowth
import Hilbert16.Separation.TwoStageMaximum
/-! # Removing the real-axis bound on a side domain

After division by a holomorphic exponential, the left and lateral
bounds are common. The real-axis bound and the additive constant
in the logarithmic growth estimate may both be individual to the
path. Two successive maximum principles remove these constants.
Source: `03-separation.tex:435–481,799–899,1335–1374`,
`04-calculus.tex:494–537,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Separation

variable {U : Set ℂ} {g Z h : ℂ → ℂ} {K c M : ℝ} {z : ℂ}

theorem sideMaximum (opened : IsOpen U) (hol : DiffContOnCl ℂ g U)
    (log : DiffContOnCl ℂ (fun z => Complex.log (Z z)) U)
    (gauge : DiffContOnCl ℂ h U)
    (positive : ∀ w ∈ closure U, 0 ≤ (h w).re)
    (upper : ∀ w ∈ closure U, 0 ≤ w.im → -(1 / 8) ≤ (Complex.log (Z w)).im)
    (lower : ∀ w ∈ closure U, w.im ≤ 0 → (Complex.log (Z w)).im ≤ 1 / 8)
    (large : ∀ w ∈ closure U, 0 < (Z w).re)
    (proper : ∀ T : ℝ, ∃ R : ℝ, ∀ w ∈ closure U, R ≤ ‖w‖ → T ≤ (Complex.log (Z w)).re)
    (base : 0 ≤ M) (growth : 0 ≤ K)
    (bound : ∀ w ∈ closure U, ‖g w‖ ≤ Real.exp (K * (Z w).re + c))
    (axis : ∃ D, ∀ w ∈ U, w.im = 0 → ‖g w‖ ≤ D)
    (edge : ∀ w ∈ frontier U, ‖g w‖ ≤ Real.exp M ∨ ‖g w‖ ≤ Real.exp (h w).re)
    (hit : z ∈ U) :
    ‖g z‖ ≤ Real.exp ((h z).re + M) := by
  obtain ⟨D, real⟩ := axis
  have cheap (w) (hw : w ∈ closure U) : ‖divideScale g h 1 w‖ ≤ ‖g w‖ := by
    rw [divideScale, norm_mul, Complex.norm_exp, Complex.ofReal_one, neg_mul, one_mul, Complex.neg_re]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (positive _ hw)))
  have angle (w) (hw : w ∈ closure U) : |(Complex.log (Z w)).im| < Real.pi / 2 := by
    rw [Complex.log_im]
    exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (large w hw))
  have side (w) (hw : w ∈ frontier U) : ‖divideScale g h 1 w‖ ≤ Real.exp M := by
    rcases edge w hw with left|right
    · exact (cheap w (frontier_subset_closure hw)).trans left
    exact divideScale_le.mpr (right.trans (Real.exp_le_exp.mpr (by rw [one_mul]; exact le_add_of_nonneg_right base)))
  have majorant (w) (hw : w ∈ closure U) :
      ‖divideScale g h 1 w‖ ≤ Real.exp c * Real.exp (K * Real.exp (Complex.log (Z w)).re) := by
    refine (cheap w hw).trans ((bound w hw).trans ?_)
    rw [← Real.exp_add, Real.exp_le_exp, add_comm c]
    refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ growth) _
    have nonzero : Z w ≠ 0 := by intro eq; have := large w hw; rw [eq, Complex.zero_re] at this; exact lt_irrefl _ this
    rw [Complex.log_re, Real.exp_log (norm_pos_iff.mpr nonzero)]
    exact Complex.re_le_norm _
  have estimate := norm_le_of_real_locus_bound (a := 3 / 2) (b := 1 / 2) (δ := 1 / 8) opened
    (divideScale_regular hol gauge 1) log (by norm_num) (by norm_num) (by linarith [Real.pi_gt_three])
    (by linarith [Real.pi_gt_three]) (Real.exp_pos c).le growth (Real.exp_pos M).le
    (fun w hw up => ⟨upper w hw up, by linarith [(abs_lt.mp (angle w hw)).2]⟩)
    (fun w hw down => ⟨by linarith [(abs_lt.mp (angle w hw)).1], lower w hw down⟩)
    proper majorant (fun w hw eq => (cheap w (subset_closure hw)).trans (real w hw eq)) side hit
  simpa only [one_mul] using divideScale_le.mp estimate

#print axioms sideMaximum

end Hilbert16.CleanRoom.Route
