import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.VerticalRoom
/-! # Leading fringe scale bounds from the original angular controls -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

theorem retained_scale_re_pos (G : AngularGeometry P) {sign : Bool} {j l : Fin m}
    (hjl : j ≤ l) {z : ℂ} (hz : z ∈ (G.room sign j).domain) :
    0 < ((G.determination sign j).scale l z).re := by
  have hL := G.reference_positive sign j l z.re hz.1
  exact (div_pos (Real.exp_pos _) (pow_pos (by linarith) _)).trans_le
    (G.retained_buffer sign j l z hjl hz)

/-- The positive buffer may be discarded while retaining the full side dominance. -/
theorem fringe_side_dominance (G : AngularGeometry P) {sign : Bool} {j : Fin m}
    {z : ℂ} (hz : z ∈ (G.room sign j).fringe) :
    G.sideWeight * (∑ l ∈ Finset.univ.filter (j < ·), ((G.determination sign j).scale l z).re) ≤
      ((G.determination sign j).scale j z).re := by
  have hL := G.reference_positive sign j j z.re hz.1.1
  have hpositive : 0 < P.scale j z.re /
      (G.constant * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1)) :=
    div_pos (Real.exp_pos _) (mul_pos G.constant_positive (Real.rpow_pos_of_pos (by linarith) _))
  linarith [G.side_buffer sign j z hz]

/-- The fixed upper bound four on the side power gives a fifth-degree lower buffer on the
whole leading fringe, with the family's common geometry constant. -/
theorem fringe_scale_lower (G : AngularGeometry P) {sign : Bool} {j : Fin m}
    {z : ℂ} (hz : z ∈ (G.room sign j).fringe) {M : ℝ} (hM : 0 < M) (hGM : G.constant ≤ M) :
    Real.exp (P.referenceLog j z.re) / (M * (1 + P.referenceLog j z.re) ^ 5) ≤
      ((G.determination sign j).scale j z).re := by
  have hL := G.reference_positive sign j j z.re hz.1.1
  have hLpos : 0 < P.referenceLog j z.re := by linarith
  have hsum : 0 ≤ ∑ l ∈ Finset.univ.filter (j < ·), ((G.determination sign j).scale l z).re := by
    apply Finset.sum_nonneg
    intro l hl
    exact (retained_scale_re_pos G (Finset.mem_filter.mp hl).2.le hz.1).le
  have hside := mul_nonneg G.sideWeight_positive.le hsum
  have hfloor : Real.exp (P.referenceLog j z.re) /
      (G.constant * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1)) ≤
      ((G.determination sign j).scale j z).re := by
    have h := G.side_buffer sign j z hz
    change G.sideWeight * _ + Real.exp (P.referenceLog j z.re) / _ ≤ _ at h
    linarith
  have hpower : Real.rpow (P.referenceLog j z.re) (G.sidePower + 1) ≤
      (1 + P.referenceLog j z.re) ^ 5 := by
    calc
      _ ≤ Real.rpow (P.referenceLog j z.re) (5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hL.le (by linarith [G.sidePower_upper])
      _ = (P.referenceLog j z.re) ^ 5 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ hLpos.le (by linarith) 5
  apply le_trans _ hfloor
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le
    (mul_pos G.constant_positive (Real.rpow_pos_of_pos hLpos _))
    (mul_le_mul hGM hpower (Real.rpow_pos_of_pos hLpos _).le hM.le)

/-- Retained scales have a common modulus upper bound when the reference logs are ordered. -/
theorem retained_scale_norm_le (G : AngularGeometry P) {sign : Bool} {j l : Fin m}
    (hjl : j ≤ l) {z : ℂ} (hz : z ∈ (G.room sign j).domain)
    (he : G.error.value z.re ≤ 1) (hlog : P.referenceLog l z.re ≤ P.referenceLog j z.re) :
    ‖(G.determination sign j).scale l z‖ ≤ Real.exp (P.referenceLog j z.re + 1) := by
  rw [BandDetermination.scale, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  linarith [(abs_le.mp (G.angular_real sign j l z hjl hz)).2]

/-- A fixed reference logarithmic gap controls the later-to-leading modulus ratio, even
where the leading real part is much smaller than its modulus. -/
theorem later_scale_norm_ratio (G : AngularGeometry P) {sign : Bool} {j l : Fin m}
    (hjl : j < l) {z : ℂ} (hz : z ∈ (G.room sign j).domain) {gap : ℝ}
    (he : G.error.value z.re ≤ 1)
    (hgap : P.referenceLog l z.re ≤ P.referenceLog j z.re - gap) :
    ‖(G.determination sign j).scale l z‖ ≤
      Real.exp (2 - gap) * ‖(G.determination sign j).scale j z‖ := by
  simp only [BandDetermination.scale, Complex.norm_exp]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [(abs_le.mp (G.angular_real sign j l z hjl.le hz)).2,
    (abs_le.mp (G.angular_real sign j j z (le_refl j) hz)).1]

end Hilbert16.MixedLayers.ChargeLeadTransition
