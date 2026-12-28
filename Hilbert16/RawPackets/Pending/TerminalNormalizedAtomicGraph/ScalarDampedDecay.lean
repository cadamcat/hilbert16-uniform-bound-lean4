import Mathlib.Analysis.ODE.ExistUnique
/-! # Scalar decay with a positive damping margin -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set

private theorem scalar_decay_upper_bound (z dz : ℝ → ℝ) (a b c F r : ℝ)
    (hc : 0 < c) (hF : 0 ≤ F) (hr : 0 ≤ r)
    (hd : ∀ t ∈ Icc a b, HasDerivAt z (dz t) t) (hstart : z a ≤ r)
    (hbound : ∀ t ∈ Icc a b, 0 ≤ z t → dz t ≤ -c * z t + F) :
    ∀ t ∈ Icc a b, z t ≤ r * Real.exp (-c * (t - a)) + F / c := by
  intro t ht
  apply le_of_forall_pos_le_add
  intro ε hε
  let B := fun s : ℝ => r * Real.exp (-c * (s - a)) + F / c + ε
  have hB (s : ℝ) : HasDerivAt B (-c * (r * Real.exp (-c * (s - a)))) s := by
    have he := (((hasDerivAt_id s).sub_const a).const_mul (-c)).exp
    change HasDerivAt (fun u : ℝ => Real.exp (-c * (u - a)))
      (Real.exp (-c * (s - a)) * (-c * 1)) s at he
    convert ((he.const_mul r).add_const (F / c)).add_const ε using 1 <;> ring
  have hpos (s : ℝ) : 0 < B s := by
    dsimp only [B]
    positivity
  have hstartB : z a ≤ B a := by
    simp only [B, sub_self, mul_zero, Real.exp_zero, mul_one]
    linarith only [hstart, div_nonneg hF hc.le, hε]
  have hupper := image_le_of_deriv_right_lt_deriv_boundary
    (show ContinuousOn z (Icc a b) from fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) hstartB hB
  apply hupper _ ht
  intro s hs heq
  have hz : 0 ≤ z s := by rw [heq]; exact (hpos s).le
  have hb := hbound s (Ico_subset_Icc_self hs) hz
  rw [heq] at hb
  dsimp only [B] at hb ⊢
  have hcancel : c * (F / c) = F := mul_div_cancel₀ F hc.ne'
  nlinarith only [hb, hcancel, mul_pos hc hε]

/-- A bounded forcing leaves an exponentially decaying initial term and
the steady bound determined by the actual positive damping margin. -/
theorem scalar_damped_decay_bound (z damping forcing : ℝ → ℝ) (a b c F r : ℝ)
    (hc : 0 < c) (hF : 0 ≤ F) (hr : 0 ≤ r)
    (hd : ∀ t ∈ Icc a b,
      HasDerivAt z (-damping t * z t + forcing t) t)
    (hdamping : ∀ t ∈ Icc a b, c ≤ damping t)
    (hforcing : ∀ t ∈ Icc a b, |forcing t| ≤ F)
    (hstart : |z a| ≤ r) :
    ∀ t ∈ Icc a b, |z t| ≤ r * Real.exp (-c * (t - a)) + F / c := by
  have hupper := scalar_decay_upper_bound z (fun t => -damping t * z t + forcing t)
    a b c F r hc hF hr hd (le_trans (le_abs_self _) hstart) (by
      intro t ht hz
      have hm := mul_le_mul_of_nonneg_right (hdamping t ht) hz
      have hf := (le_abs_self (forcing t)).trans (hforcing t ht)
      linarith only [hm, hf])
  have hlower := scalar_decay_upper_bound (fun t => -z t)
    (fun t => -(-damping t * z t + forcing t)) a b c F r hc hF hr
    (fun t ht => (hd t ht).neg) (le_trans (neg_le_abs _) hstart) (by
      intro t ht hz
      have hm := mul_le_mul_of_nonneg_right (hdamping t ht) hz
      have hf := (neg_le_abs (forcing t)).trans (hforcing t ht)
      linarith only [hm, hf])
  intro t ht
  exact abs_le.mpr ⟨by linarith only [hlower t ht], hupper t ht⟩

end Hilbert16.RawPackets
