import Mathlib.Analysis.ODE.ExistUnique
/-! # Scalar damping with an increasing forcing primitive -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set

private theorem scalar_damped_integral_upper (z dz ψ dψ : ℝ → ℝ) (a b c r : ℝ)
    (hc : 0 < c) (hr : 0 ≤ r)
    (hd : ∀ t ∈ Icc a b, HasDerivAt z (dz t) t)
    (hψ : ∀ t, HasDerivAt ψ (dψ t) t)
    (hincreasing : ∀ t ∈ Icc a b, ψ a ≤ ψ t)
    (hstart : z a ≤ r)
    (hbound : ∀ t ∈ Icc a b, 0 ≤ z t → dz t ≤ -c*z t+dψ t) :
    ∀ t ∈ Icc a b, z t ≤ r*Real.exp (-c*(t-a))+ψ t-ψ a := by
  intro t ht
  apply le_of_forall_pos_le_add
  intro ε hε
  let B := fun s : ℝ => r*Real.exp (-c*(s-a))+ψ s-ψ a+ε
  have hB (s : ℝ) : HasDerivAt B
      (-c*(r*Real.exp (-c*(s-a)))+dψ s) s := by
    have he := (((hasDerivAt_id s).sub_const a).const_mul (-c)).exp
    simp only [id_eq] at he
    convert ((((he.const_mul r).add (hψ s)).sub_const (ψ a)).add_const ε) using 1 <;> ring
  have hstartB : z a ≤ B a := by
    simp only [B,sub_self,mul_zero,Real.exp_zero,mul_one]
    linarith only [hstart,hε]
  have hupper := image_le_of_deriv_right_lt_deriv_boundary
    (show ContinuousOn z (Icc a b) from fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    hstartB hB
  apply hupper _ ht
  intro s hs heq
  have hinc := hincreasing s (Ico_subset_Icc_self hs)
  have hz : 0 ≤ z s := by
    rw [heq]
    dsimp only [B]
    linarith only [mul_nonneg hr (Real.exp_nonneg (-c*(s-a))),hinc,hε]
  have hb := hbound s (Ico_subset_Icc_self hs) hz
  rw [heq] at hb
  dsimp only [B] at hb ⊢
  nlinarith only [hb,mul_nonneg hc.le (sub_nonneg.mpr hinc),mul_pos hc hε]

/-- An increasing primitive bounds the accumulated forcing without
dividing its pointwise size by the damping. This retains control when
the forcing and damping clocks have an unbounded ratio. -/
theorem scalar_damped_integral_bound (z forcing ψ dψ : ℝ → ℝ) (a b c r : ℝ)
    (hc : 0 < c) (hr : 0 ≤ r)
    (hd : ∀ t ∈ Icc a b, HasDerivAt z (-c*z t+forcing t) t)
    (hψ : ∀ t, HasDerivAt ψ (dψ t) t)
    (hincreasing : ∀ t ∈ Icc a b, ψ a ≤ ψ t)
    (hforcing : ∀ t ∈ Icc a b, |forcing t| ≤ dψ t)
    (hstart : |z a| ≤ r) :
    ∀ t ∈ Icc a b, |z t| ≤ r*Real.exp (-c*(t-a))+ψ t-ψ a := by
  have hu := scalar_damped_integral_upper z (fun t => -c*z t+forcing t)
    ψ dψ a b c r hc hr hd hψ hincreasing ((le_abs_self _).trans hstart) (by
      intro t ht _
      linarith only [(le_abs_self (forcing t)).trans (hforcing t ht)])
  have hl := scalar_damped_integral_upper (fun t => -z t)
    (fun t => -(-c*z t+forcing t)) ψ dψ a b c r hc hr
    (fun t ht => (hd t ht).neg) hψ hincreasing ((neg_le_abs _).trans hstart) (by
      intro t ht _
      linarith only [(neg_le_abs (forcing t)).trans (hforcing t ht)])
  intro t ht
  exact abs_le.mpr ⟨by linarith only [hl t ht],hu t ht⟩

end Hilbert16.RawPackets
