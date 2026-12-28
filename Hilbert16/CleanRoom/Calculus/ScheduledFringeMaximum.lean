import Mathlib.Analysis.Complex.AbsMax
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledFringeGauge
import Hilbert16.CleanRoom.Calculus.ScheduledLocalCorrection
import Hilbert16.Separation.RateDefects
/-! # A local comparison above a good collar

Apply Cauchy correction to the weighted function on the part
of the disc above the join. The bottom estimate and the weak
growth bound on the circular arc pay the boundary of this set.
Source: `03-separation.tex:337–377,959–1058,1335–1374`,
`04-calculus.tex:407–429,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {s : Bool} {z : ℂ} {r : ℝ} {K : ℝ}

set_option maxHeartbeats 1500000 in
theorem fringeMaximum (nonneg : 0 ≤ K) :
    ∃ start, ∀ {s : Bool} {z : ℂ} {r c B : ℝ} {f : ℂ → ℂ} {U : Set ℂ},
      0 < r → 0 ≤ c → 0 ≤ B → IsOpen U → z ∈ U →
      (∀ w ∈ closure U, ‖w - z‖ ≤ r ∧ -(r / 8) ≤ signedHeight s (w - z)) →
      (∀ w ∈ U, start < w.re ∧ |w.im| ≤ 1) →
      (∀ w ∈ closure U, ContDiffAt ℝ 1 f w) →
      (∀ w ∈ U, ‖pathDefect f w‖ ≤ Real.exp (-c) * (K * Real.exp (-w.re))) →
      (∀ w ∈ frontier U, ‖f w‖ ≤ B * Real.exp (-c) ∨ (‖w - z‖ = r ∧ ‖f w‖ ≤ B * Real.exp (c / 32))) →
      ‖f z‖ ≤ (B + 2) * Real.exp (-(c / 8)) := by
  obtain ⟨start, correct⟩ := localCorrection nonneg one_pos
  refine ⟨start, ?_⟩
  intro s z r c B f U pos price zero opened hit shape strip smooth defect front
  let W := fun w => Complex.exp ((c : ℂ) * fringeGauge s z r w)
  have analytic (w) : AnalyticAt ℂ W w :=
    (analyticAt_const.mul (fringeGauge_analytic s z r)).cexp'
  have weight (w) : ‖W w‖ = Real.exp (c * (fringeGauge s z r w).re) := by
    unfold W
    rw [Complex.norm_exp, Complex.re_ofReal_mul]
  let g := fun w => W w * f w
  have regular (w) (hw : w ∈ closure U) : ContDiffAt ℝ 1 g w :=
    ((analytic w).contDiffAt.restrict_scalars ℝ).mul (smooth w hw)
  have bound (w) (hw : w ∈ closure U) :=
    fringeGauge_bound pos (shape w hw).1 (shape w hw).2
  have pay (w) (hw : w ∈ closure U) : ‖W w‖ * Real.exp (-c) ≤ 1 := by
    rw [weight, ← Real.exp_add, Real.exp_le_one_iff]
    linarith [mul_le_mul_of_nonneg_left (bound w hw).1 price]
  have source (w) (hw : w ∈ U) : ‖pathDefect g w‖ ≤ K * Real.exp (-w.re) := by
    have cl := subset_closure hw
    have hol := (analytic w).differentiableAt
    unfold g
    rw [pathDefect_mul (hol.restrictScalars ℝ) ((smooth w cl).differentiableAt (by simp)),
      pathDefect_eq_zero_of_differentiableAt hol, mul_zero, add_zero, norm_mul]
    refine (mul_le_mul_of_nonneg_left (defect w hw) (norm_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (pay w cl)
  obtain ⟨h, hol, close⟩ := correct opened
    (fun w hw => (regular w (subset_closure hw)).contDiffWithinAt)
    (fun w hw => (regular w hw).continuousAt.continuousWithinAt) strip source
  have bounded : Bornology.IsBounded U := (Metric.isBounded_closedBall (x := z) (r := r)).subset
    (fun w hw => by rw [Metric.mem_closedBall, dist_eq_norm]; exact (shape w (subset_closure hw)).1)
  have inner : ‖h z‖ ≤ 1 + B := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le bounded hol _ (subset_closure hit)
    intro w hw
    have cl := frontier_subset_closure hw
    refine (norm_le_norm_sub_add _ _).trans (add_le_add (close w) ?_)
    unfold g
    rw [norm_mul]
    rcases front w hw with small | ⟨edge, small⟩
    · refine (mul_le_mul_of_nonneg_left small (norm_nonneg _)).trans ?_
      rw [mul_left_comm]
      exact mul_le_of_le_one_right zero (pay w cl)
    refine (mul_le_mul_of_nonneg_left small (norm_nonneg _)).trans ?_
    rw [mul_left_comm, weight, ← Real.exp_add]
    apply mul_le_of_le_one_right zero
    rw [Real.exp_le_one_iff]
    linarith [mul_le_mul_of_nonneg_left ((bound w cl).2 edge) price]
  have atPoint := (norm_le_norm_sub_add (g z) (h z)).trans
    (add_le_add (by rw [norm_sub_rev]; exact close z : ‖g z - h z‖ ≤ 1) inner)
  unfold g at atPoint
  rw [norm_mul, weight, fringeGauge_center, show c * (1 / 8) = c / 8 by ring] at atPoint
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  linarith

#print axioms fringeMaximum

end Hilbert16.CleanRoom.Route
