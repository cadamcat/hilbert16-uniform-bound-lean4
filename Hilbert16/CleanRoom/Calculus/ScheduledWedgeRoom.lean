import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Pending.InnerSafeBox
/-! # Room for a logarithmic box on a late column

If the entering exceptional term is large, the preceding speed
is at least exponential in that term. The logarithmic box then
lies within the available one-unit interval on its left.
Source: `02-flags.tex:802–805,905–906`,
`03-separation.tex:483–499,1380–1393`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open private uniform_entering_speed from Hilbert16.Separation.Pending.InnerSafeBox
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

private theorem boxSpeed (A : ControlledPacketTests F b R ι) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i (p q : Fin m), q.val + 1 = p.val →
      let T := A.test i
      let D := T.path.enteringExceptional p
      B < D → 1 ≤ Real.log (2 + D) ∧ ∀ u, T.geometry.commonStart < u →
        4 * Real.log (2 + D) ≤ T.path.rate q u := by
  let M := 8 * (A.commonBound * Real.exp A.startFloor)
  obtain ⟨L, bound⟩ := eventually_atTop.mp ((Real.tendsto_exp_div_pow_atTop 1).eventually_ge_atTop M)
  let B := max (max L (Real.exp 1)) A.commonBound
  have large : A.commonBound ≤ B := le_max_right _ _
  refine ⟨B, A.commonBound_positive.le.trans large, ?_⟩
  intro i p q next T D big
  have exp : Real.exp 1 ≤ D := ((le_max_right _ _).trans (le_max_left _ _)).trans big.le
  have one : 1 ≤ D := (Real.one_le_exp zero_le_one).trans exp
  have pos := zero_lt_one.trans_le one
  have earlier : 0 < p.val := by omega
  have high : L ≤ D := ((le_max_left _ _).trans (le_max_left _ _)).trans big.le
  have paid := bound D high
  rw [pow_one, le_div_iff₀ pos] at paid
  refine ⟨(Real.le_log_iff_exp_le (by linarith)).mpr (by linarith), fun u past => ?_⟩
  have rate := uniform_entering_speed (A := A) i true p earlier u past (large.trans_lt big)
  rw [show (⟨p.val - 1, by omega⟩ : Fin m) = q from Fin.ext (by simp only; omega)] at rate
  refine le_trans ?_ rate
  change 4 * Real.log (2 + D) ≤ Real.exp (D - A.startFloor) / A.commonBound
  rw [Real.exp_sub, le_div_iff₀ A.commonBound_positive, le_div_iff₀ (Real.exp_pos _)]
  have crude : 4 * Real.log (2 + D) ≤ 8 * D := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 2 + D)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right crude A.commonBound_positive.le)
    (Real.exp_pos _).le).trans (by unfold M at paid; linarith)

theorem wedgeBoxRoom (A : ControlledPacketTests F b R ι) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i (p q : Fin m), q.val + 1 = p.val →
      let T := A.test i
      let D := T.path.enteringExceptional p
      B < D → 1 ≤ Real.log (2 + D) ∧ ∀ a u, T.geometry.commonStart < a → a + 1 ≤ u →
        4 * Real.log (2 + D) ≤ T.path.referenceLog q u - T.path.referenceLog q a := by
  obtain ⟨B, pos, rate⟩ := boxSpeed A
  refine ⟨B, pos, ?_⟩
  intro i p q next T D large
  obtain ⟨low, speed⟩ := rate i p q next large
  refine ⟨low, ?_⟩
  intro a u past length
  have lt : a < u := by linarith
  have smooth := T.path.referenceLog_smooth q
  obtain ⟨v, inside, slope⟩ := exists_deriv_eq_slope (T.path.referenceLog q) lt smooth.continuous.continuousOn
    (smooth.differentiable (by simp)).differentiableOn
  have paid := speed v (past.trans inside.1)
  change 4 * Real.log (2 + D) ≤ deriv (T.path.referenceLog q) v at paid
  rw [slope, le_div_iff₀ (sub_pos.mpr lt)] at paid
  exact (le_mul_of_one_le_right (by linarith : 0 ≤ 4 * Real.log (2 + D)) (by linarith : 1 ≤ u - a)).trans paid

#print axioms wedgeBoxRoom

end Hilbert16.CleanRoom.Route
