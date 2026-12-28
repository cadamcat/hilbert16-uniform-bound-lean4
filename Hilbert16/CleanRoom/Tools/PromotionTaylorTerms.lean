import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterTerms
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.VisibleExit
/-! # The negligible center and the large-transverse Taylor limit

A center tolerance above the twice-common-multiple exponent makes
every lower normalized derivative tend to zero. A nonzero Taylor
limit then gives visibility on the same inherited-floor clock as
the transverse value. Source: `05-elimination.tex:836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n d k : ℕ} (f : PacketFormula d n m k) (z : Fin n)
  {p l : ℕ} {a : ℕ → Space (n+k)}
  {inputs : Fin d → Space (n+k) → ℝ} {scales : Space (n+k) → Space m}

/-- The measured negligible-center bound, at the actual center
inputs, forces the lower normalized derivatives to vanish. -/
theorem lower_terms_of_coarse (multiple : ∀ j, 1 ≤ j → j ≤ p → j ∣ l)
    (pos : 0 < l) {ρ : ℕ → ℝ} (positive : ∀ a, 0 < ρ a)
    (lim : Tendsto ρ atTop (𝓝 0))
    (bound : ∀ᶠ q in atTop,
      (f.centerSum z p l (p-1)).eval inputs scales (a q) ≤ ρ q ^ (2 * (2*l)))
    (i : ℕ) (hi : i < p-1) :
    Tendsto (fun q => ambientJet (List.replicate i (Fin.castAdd k z))
      (f.eval inputs scales) (a q) / ρ q ^ (p-i)) atTop (𝓝 0) := by
  have small : Tendsto (fun q => ρ q ^ 2 / ρ q) atTop (𝓝 0) := by
    apply lim.congr
    intro q
    rw [pow_two,mul_div_cancel_right₀ _ (ne_of_gt (positive q))]
  apply VisibleCenter.smaller_scale (by omega : 0 < p-i) (s := fun q => ρ q ^ 2)
    (K := 1) positive _ small
  filter_upwards [bound] with q h
  have term := f.derivative_le_of_coarse z multiple pos i hi (a q) (positive q).le 2 h
  simpa only [one_mul,← pow_mul] using term

#print axioms lower_terms_of_coarse

end Hilbert16.CleanRoom.PacketFormula

namespace Hilbert16.CleanRoom.VisibleCenter

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- Visibility of a physical transverse coordinate transfers to a
calibrated positive width on the same clock. A bounded signed ratio
consumes at most one more floor power. -/
theorem visible_of_calibrated_ratio {δ : NumericalWidth} {v ρ : ℕ → ℝ} {c : ℝ}
    (visible : Visible δ v) (positive : ∀ᶠ a in atTop, 0 < ρ a)
    (ratio : Tendsto (fun a => v a / ρ a) atTop (𝓝 c)) : Visible δ ρ := by
  obtain ⟨K,hK,lower⟩ := visible
  let C := |c|+1
  have hC : 0 < C := by dsimp [C]; positivity
  have bounded := (continuous_abs.continuousAt.tendsto.comp ratio).eventually
    (gt_mem_nhds (show |c| < C by dsimp [C]; linarith))
  refine ⟨K+1,by omega,?_⟩
  filter_upwards [lower,positive,bounded,δ.tends_zero.eventually (gt_mem_nhds (one_div_pos.mpr hC))]
    with a hl hp hb small
  change |v a / ρ a| < C at hb
  rw [abs_div,abs_of_pos hp] at hb
  have size := (div_lt_iff₀ hp).mp hb
  rw [pow_succ,abs_of_pos hp]
  calc δ.value a ^ K * δ.value a ≤ |v a| * δ.value a := mul_le_mul_of_nonneg_right hl (δ.positive a).le
    _ ≤ (C * ρ a) * (1/C) := mul_le_mul size.le small.le (δ.positive a).le (by positivity)
    _ = ρ a := by field_simp [ne_of_gt hC]

/-- The large-transverse Taylor value is visible relative to the
inherited floor wherever the transverse width is visible. -/
theorem visible_of_promoted_limit {δ : NumericalWidth} {ρ G : ℕ → ℝ}
    {m : ℕ} {c : ℝ} (pos : ∀ a, 0 < ρ a) (width : Visible δ ρ)
    (nonzero : c ≠ 0) (limit : Tendsto (fun a => G a / ρ a ^ m) atTop (𝓝 c)) :
    Visible δ G := by
  obtain ⟨K,hK,lower⟩ := width
  have unit := (continuous_abs.continuousAt.tendsto.comp limit).eventually
    (lt_mem_nhds (half_lt_self (abs_pos.mpr nonzero)))
  refine ⟨K*m+1,by omega,?_⟩
  filter_upwards [unit,lower,δ.tends_zero.eventually (gt_mem_nhds (half_pos (abs_pos.mpr nonzero)))] with a hu hl hs
  change |c|/2 < |G a / ρ a ^ m| at hu
  rw [abs_div,abs_of_pos (pow_pos (pos a) m)] at hu
  have hv : |c|/2 * ρ a ^ m ≤ |G a| := (le_div_iff₀ (pow_pos (pos a) m)).mp hu.le
  rw [abs_of_pos (pos a)] at hl
  calc δ.value a ^ (K*m+1) = δ.value a * (δ.value a ^ K) ^ m := by rw [pow_succ,pow_mul,mul_comm]
    _ ≤ (|c|/2) * ρ a ^ m := mul_le_mul hs.le
      (pow_le_pow_left₀ (pow_pos (δ.positive a) K).le hl m)
      (pow_pos (pow_pos (δ.positive a) K) m).le (by positivity)
    _ ≤ |G a| := hv

/-- In a coarse mode, a visible normalized scalar forces its leading
monomial to be negligible along the very same selected clock. -/
theorem leading_negligible_of_promoted_limit {δ : NumericalWidth} {ρ G a f : ℕ → ℝ}
    {m : ℕ} {c : ℝ} (pos : ∀ q, 0 < ρ q) (width : Visible δ ρ)
    (nonzero : c ≠ 0) (limit : Tendsto (fun q => G q / ρ q ^ m) atTop (𝓝 c))
    (factor : ∀ᶠ q in atTop, f q = a q * G q) (small : FloorNegligible δ f) :
    FloorNegligible δ a := by
  obtain ⟨K,hK,lower⟩ := visible_of_promoted_limit pos width nonzero limit
  intro N
  filter_upwards [lower,factor,small (K+N)] with q hl hf hs
  rw [Real.norm_eq_abs,hf,abs_mul,pow_add] at hs
  rw [Real.norm_eq_abs]
  apply le_of_mul_le_mul_left _ (pow_pos (δ.positive q) K)
  exact (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans (by rwa [mul_comm] at hs)

#print axioms visible_of_calibrated_ratio
#print axioms visible_of_promoted_limit
#print axioms leading_negligible_of_promoted_limit

end Hilbert16.CleanRoom.VisibleCenter
