import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeCover
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InnerBarrierAngle
/-! # A tilt for the corrected scale throughout a wedge

A unit additive correction leaves at least half the cosine margin
of every retained scale once its real part exceeds four. Use the
minimum of the resulting positive tilts over the finitely many
bands. The comparison uses the principal logarithm in the right
half-plane.
Source: `02-flags.tex:581–630`, `03-separation.tex:315–433,435–481`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

private theorem scaleTilt {Z z : ℂ} {a : ℝ} (pos : 0 < Z.re) (small : 4 * |a * z.im| ≤ 2 * Real.cos Z.arg) :
    Real.exp (a * z.re) / 2 * Z.re ≤ (Z * Complex.exp ((a : ℂ) * z)).re := by
  have angle := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl pos)
  have gap : Real.cos Z.arg ≤ Real.pi / 2 - |Z.arg| := by
    rw [← Real.cos_abs, ← Real.sin_pi_div_two_sub]
    exact Real.sin_le (by linarith)
  have trig := cos_half_le_cos_add angle (by linarith : |a * z.im| ≤ (Real.pi / 2 - |Z.arg|) / 2)
  have nonzero : Z ≠ 0 := by intro h; rw [h, Complex.zero_re] at pos; exact lt_irrefl _ pos
  calc
    _ = ‖Z‖ * Real.exp (a * z.re) * (Real.cos Z.arg / 2) := by
      nth_rw 1 [← Complex.norm_mul_cos_arg Z]
      ring
    _ ≤ ‖Z‖ * Real.exp (a * z.re) * Real.cos (Z.arg + a * z.im) :=
      mul_le_mul_of_nonneg_left trig (by positivity)
    _ = _ := by
      conv_rhs => arg 1; lhs; rw [← Complex.exp_log nonzero]
      rw [← Complex.exp_add, Complex.exp_re, Complex.add_re, Real.exp_add,
        ← Complex.norm_exp (Complex.log Z), Complex.exp_log nonzero]
      simp [Complex.mul_re, Complex.mul_im, Complex.log_im]

theorem correctedScale {Z S : ℂ} (high : 4 ≤ Z.re) (close : ‖S - Z‖ ≤ 1) :
    1 ≤ S.re ∧ |Real.log ‖S‖ - Real.log ‖Z‖| ≤ 1 / 2 ∧ Real.cos Z.arg ≤ 2 * Real.cos S.arg := by
  have re : |S.re - Z.re| ≤ 1 := (Complex.abs_re_le_norm (S - Z)).trans close
  have diff : |‖S‖ - ‖Z‖| ≤ 1 := (abs_norm_sub_norm_le _ _).trans close
  obtain ⟨left, right⟩ := abs_le.mp diff
  have hZ := Complex.re_le_norm Z
  have hS := Complex.re_le_norm S
  have low : 3 ≤ S.re := by linarith [(abs_le.mp re).1]
  have zpos : 0 < ‖Z‖ := by linarith
  have spos : 0 < ‖S‖ := by linarith
  refine ⟨by linarith, ?_, ?_⟩
  · have exp : (1 : ℝ) / 2 + 1 ≤ Real.exp (1 / 2) := Real.add_one_le_exp _
    rw [abs_sub_le_iff]
    constructor
    · rw [← Real.log_div spos.ne' zpos.ne', Real.log_le_iff_le_exp (by positivity), div_le_iff₀ zpos]
      nlinarith
    · rw [← Real.log_div zpos.ne' spos.ne', Real.log_le_iff_le_exp (by positivity), div_le_iff₀ spos]
      nlinarith
  · rw [Complex.cos_arg (norm_pos_iff.mp zpos), Complex.cos_arg (norm_pos_iff.mp spos),
      ← mul_div_assoc, div_le_div_iff₀ zpos spos]
    nlinarith [mul_le_mul_of_nonneg_left (show ‖S‖ ≤ ‖Z‖ + 1 by linarith)
      (by linarith : 0 ≤ Z.re), mul_le_mul_of_nonneg_right (show Z.re - 1 ≤ S.re by
        linarith [(abs_le.mp re).1]) zpos.le]

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {G : AngularGeometry P} {s : Bool} {j p : Fin m} {z : ℂ}

set_option maxHeartbeats 1100000 in
theorem retainedTilt (G : AngularGeometry P) :
    ∃ a : ℝ, 0 < a ∧ ∀ s j p, j ≤ p → ∀ z ∈ (G.room s j).domain, 0 ≤ signedHeight s z →
      signedHeight s z ≤ (G.room s j).good z.re → G.error.value z.re ≤ 1 / 2 →
      let Z := (G.determination s j).scale p z
      4 ≤ Z.re → ∀ S : ℂ, ‖S - Z‖ ≤ 1 →
        1 ≤ S.re ∧ |(Complex.log S).im| < Real.pi / 2 ∧
        |(Complex.log S).re - P.referenceLog p z.re| ≤ 1 ∧
        Real.exp (a * z.re) / 2 * S.re ≤ (S * Complex.exp ((a : ℂ) * z)).re := by
  obtain ⟨a, a0, lower⟩ := exists_pos_le_on (finite_univ (α := Fin m))
    (fun j => G.epsilon j / (4 * G.constant)) (fun j _ => div_pos (G.epsilon_positive j)
      (mul_pos four_pos G.constant_positive))
  refine ⟨a, a0, ?_⟩
  intro s j p later z room up below small Z high S close
  obtain ⟨low, logs, margin⟩ := correctedScale high close
  have pos := zero_lt_one.trans_le low
  refine ⟨low, by rw [Complex.log_im]; exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl pos), ?_, scaleTilt pos ?_⟩
  · rw [Complex.log_re]
    have eq : Real.log ‖Z‖ = ((G.determination s j).logarithm p z).re := by
      rw [show Z = Complex.exp _ from rfl, Complex.norm_exp, Real.log_exp]
    rw [eq] at logs
    have accuracy := (G.angular_real s j p z later room).trans small
    rw [abs_le] at logs accuracy ⊢
    constructor <;> linarith
  · have speed := G.rates_positive s j z.re room.1
    have cosine := cosine_ge_good_of_below G room later up below (by linarith)
    have identity : Real.cos Z.arg = Real.cos (((G.determination s j).logarithm p z).im) := by
      rw [Complex.cos_arg (show Z ≠ 0 from Complex.exp_ne_zero _)]
      unfold Z BandDetermination.scale
      rw [Complex.exp_re, Complex.norm_exp, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
    rw [← identity] at cosine
    refine le_trans ?_ (cosine.trans margin)
    rw [abs_mul, abs_of_pos a0]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (G.angular_width s j z room) a0.le) four_pos.le).trans ?_
    have paid := (le_div_iff₀ (mul_pos four_pos G.constant_positive)).mp (lower j (mem_univ _))
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right speed]
    linarith

#print axioms correctedScale
#print axioms retainedTilt

end Hilbert16.CleanRoom.Route
