import Hilbert16.CleanRoom.Calculus.ScheduledLocalCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledVerticalEnds
import Hilbert16.Separation.RateDefects
/-! # A comparison on a bounded part of one lateral band

Apply the area correction to the logarithm and to the error being
estimated. The real part of the logarithm tracks the reference
within one unit before correction. The width of the one-sided
phase range leaves room for both corrected vertical barriers.
Source: `03-separation.tex:337–377,435–499,1355–1374`,
`04-calculus.tex:540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Separation

private theorem end_after_correction {f g : ℂ} {A η x : ℝ} (pos : 0 < A) (tol : 0 < η) (large : 0 ≤ x)
    (close : ‖g - f‖ ≤ η) (bound : ‖f‖ ≤ Real.exp (A * Real.exp x)) :
    ‖g‖ ≤ 2 * η * Real.exp ((A + η⁻¹) * Real.exp x) := by
  let W := (A + η⁻¹) * Real.exp x
  have one : 1 ≤ η * Real.exp (η⁻¹ * Real.exp x) := by
    have low := le_mul_of_one_le_right (inv_pos.mpr tol).le (Real.one_le_exp large)
    have h := low.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    simpa only [mul_inv_cancel₀ tol.ne'] using mul_le_mul_of_nonneg_left h tol.le
  have first : ‖f‖ ≤ η * Real.exp W := by
    unfold W
    rw [add_mul, Real.exp_add, mul_comm (Real.exp (A * Real.exp x)), ← mul_assoc]
    exact bound.trans (le_mul_of_one_le_left (Real.exp_pos _).le one)
  have second : η ≤ η * Real.exp W := le_mul_of_one_le_right tol.le (Real.one_le_exp (by unfold W; positivity))
  change ‖g‖ ≤ 2 * η * Real.exp W
  linarith [norm_le_norm_sub_add g f]

theorem bandMaximum {K η : ℝ} (nonneg : 0 ≤ K) (tol : 0 < η) :
    ∃ start : ℝ, ∀ {U : Set ℂ} {f L : ℂ → ℂ} {A x y t : ℝ},
      IsOpen U → Bornology.IsBounded U →
      (∀ w ∈ U, start < w.re ∧ |w.im| ≤ 1) →
      ContDiffOn ℝ 1 f U → ContinuousOn f (closure U) →
      ContDiffOn ℝ 1 L U → ContinuousOn L (closure U) →
      (∀ w ∈ U, ‖pathDefect f w‖ ≤ K * Real.exp (-w.re)) →
      (∀ w ∈ U, ‖pathDefect L w‖ ≤ K * Real.exp (-w.re)) →
      (∀ w ∈ closure U, |(L w).im| ≤ Real.pi / 4) →
      0 < A → 0 ≤ x → 0 ≤ y →
      (∀ w ∈ frontier U, ‖f w‖ ≤ η ∨
        ((L w).re ≤ x + 1 ∧ ‖f w‖ ≤ Real.exp (A * Real.exp x)) ∨
        (y - 1 ≤ (L w).re ∧ ‖f w‖ ≤ Real.exp (A * Real.exp y))) →
      ∀ z ∈ U, |(L z).re - t| ≤ 1 →
        3 * x ≤ t → 3 * (Real.log (2 * (A + η⁻¹)) + 4) ≤ t →
        6 * t + 5 * Real.log (2 * (A + η⁻¹)) + 30 ≤ y →
        ‖f z‖ ≤ (2 * Real.exp 2 + 1) * η := by
  obtain ⟨a, correct⟩ := localCorrection nonneg tol
  obtain ⟨b, coordinate⟩ := localCorrection nonneg (lt_min zero_lt_one (show 0 < Real.pi / 36 by positivity))
  refine ⟨max a b, ?_⟩
  intro U f L A x y t openU bounded strip smooth cont smoothL contL defect defectL angle
    pos x0 y0 front z inside height early large later
  obtain ⟨h, hol, close⟩ := correct openU smooth cont
    (fun w hw => ⟨(le_max_left _ _).trans_lt (strip w hw).1, (strip w hw).2⟩) defect
  obtain ⟨J, coord, near⟩ := coordinate openU smoothL contL
    (fun w hw => ⟨(le_max_right _ _).trans_lt (strip w hw).1, (strip w hw).2⟩) defectL
  have re (w : ℂ) : |(J w).re - (L w).re| ≤ 1 :=
    (Complex.abs_re_le_norm (J w - L w)).trans ((near w).trans (min_le_left _ _))
  have im (w : ℂ) (hw : w ∈ closure U) : |(J w).im| ≤ 5 * Real.pi / 18 := by
    have d : |(J w).im - (L w).im| ≤ Real.pi / 36 :=
      (Complex.abs_im_le_norm (J w - L w)).trans ((near w).trans (min_le_right _ _))
    rw [abs_le] at d ⊢
    constructor <;> linarith [(abs_le.mp (angle w hw)).1, (abs_le.mp (angle w hw)).2]
  have edges (w : ℂ) (hw : w ∈ frontier U) : ‖h w‖ ≤ 2 * η ∨
      ((J w).re ≤ x + 2 ∧ ‖h w‖ ≤ 2 * η * Real.exp ((A + η⁻¹) * Real.exp x)) ∨
      (y - 2 ≤ (J w).re ∧ ‖h w‖ ≤ 2 * η * Real.exp ((A + η⁻¹) * Real.exp y)) := by
    rcases front w hw with small | ⟨le, cost⟩ | ⟨ge, cost⟩
    · exact Or.inl (by linarith [norm_le_norm_sub_add (h w) (f w), close w])
    · exact Or.inr (Or.inl ⟨by linarith [(abs_le.mp (re w)).2], end_after_correction pos tol x0 (close w) cost⟩)
    · exact Or.inr (Or.inr ⟨by linarith [(abs_le.mp (re w)).1], end_after_correction pos tol y0 (close w) cost⟩)
  have hz : |(J z).re - t| ≤ 2 := by
    rw [abs_le] at height ⊢
    constructor <;> linarith [(abs_le.mp (re z)).1, (abs_le.mp (re z)).2]
  have estimate := verticalEnds bounded hol coord (by positivity : 0 < 2 * η)
    (by positivity : 0 < A + η⁻¹) im edges inside hz early large later
  linarith [norm_le_norm_sub_add (f z) (h z), norm_sub_rev (f z) (h z), close z]

#print axioms bandMaximum

end Hilbert16.CleanRoom.Route
