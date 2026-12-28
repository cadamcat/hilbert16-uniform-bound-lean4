import Hilbert16.TerminalAnnuli.MixedVariation
/-! # Interior displacement under two decaying endpoint forcings -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set

/-- A comparison primitive controls displacement on an arbitrary closed
interval, with no damping or smallness assumption on the state. -/
theorem scalar_displacement_le_of_deriv_le (a b : ℝ) (y dy ψ dψ : ℝ → ℝ)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (dy t) t)
    (hψ : ∀ t ∈ Icc a b, HasDerivAt ψ (dψ t) t)
    (hb : ∀ t ∈ Icc a b, |dy t| ≤ dψ t) :
    ∀ t ∈ Icc a b, |y t-y a| ≤ ψ t-ψ a := by
  have hyc : ContinuousOn y (Icc a b) :=
    fun t ht => (hy t ht).continuousAt.continuousWithinAt
  have hψc : ContinuousOn ψ (Icc a b) :=
    fun t ht => (hψ t ht).continuousAt.continuousWithinAt
  have hB : ContinuousOn (fun t => ψ t-ψ a) (Icc a b) := hψc.sub continuousOn_const
  have hB' : ∀ t ∈ Ico a b,
      HasDerivWithinAt (fun t => ψ t-ψ a) (dψ t) (Ici t) t :=
    fun t ht => ((hψ t (Ico_subset_Icc_self ht)).sub_const (ψ a)).hasDerivWithinAt
  have hu := image_le_of_deriv_right_le_deriv_boundary (f := fun t => y t-y a)
    (f' := dy) (hyc.sub continuousOn_const)
    (fun t ht => ((hy t (Ico_subset_Icc_self ht)).sub_const (y a)).hasDerivWithinAt)
    (by simp) hB hB'
    (fun t ht => (le_abs_self _).trans (hb t (Ico_subset_Icc_self ht)))
  have hl := image_le_of_deriv_right_le_deriv_boundary (f := fun t => -(y t-y a))
    (f' := fun t => -dy t) (hyc.sub continuousOn_const).neg
    (fun t ht => ((hy t (Ico_subset_Icc_self ht)).sub_const (y a)).neg.hasDerivWithinAt)
    (by simp) hB hB'
    (fun t ht => (neg_le_abs _).trans (hb t (Ico_subset_Icc_self ht)))
  intro t ht
  exact abs_le.mpr ⟨by linarith only [hl ht],hu ht⟩

/-- The length factor in the field cancels when the fast layers are
integrated. Only the distances from the two endpoints remain.
Source: 08-mixed.tex:24–39,285–292; 10-terminal.tex:973–1029. -/
theorem scalar_two_endpoint_displacement (y dy : ℝ → ℝ) (L k H : ℝ)
    (hk : 0 < k) (hH : 0 ≤ H)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (dy t) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1,
      |dy t| ≤ H*L*(Real.exp (-k*L*t)+Real.exp (-k*L*(1-t))))
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    |y t-y s| ≤ (H/k)*(Real.exp (-k*L*s)+Real.exp (-k*L*(1-t))) := by
  let ψ := fun u : ℝ => (H/k)*(-Real.exp (-k*L*u)+Real.exp (-k*L*(1-u)))
  have hψ (u : ℝ) : HasDerivAt ψ
      (H*L*(Real.exp (-k*L*u)+Real.exp (-k*L*(1-u)))) u := by
    have hleft := (((hasDerivAt_id u).const_mul (-k*L)).exp).neg
    have hright := (((hasDerivAt_id u).const_sub 1).const_mul (-k*L)).exp
    simp only [id_eq] at hleft hright
    convert (hleft.add hright).const_mul (H/k) using 1 <;> field_simp [hk.ne'] <;> ring
  have hi : Icc s t ⊆ Icc (0 : ℝ) 1 := fun _ hu => ⟨hs.trans hu.1,hu.2.trans ht⟩
  have hm := scalar_displacement_le_of_deriv_le s t y dy ψ _
    (fun u hu => hd u (hi hu)) (fun u _ => hψ u) (fun u hu => hb u (hi hu)) t ⟨hst,le_rfl⟩
  refine hm.trans ?_
  dsimp only [ψ]
  have hnonneg : 0 ≤ H/k := div_nonneg hH hk.le
  nlinarith only [mul_nonneg hnonneg (Real.exp_nonneg (-k*L*t)),
    mul_nonneg hnonneg (Real.exp_nonneg (-k*L*(1-s)))]

end Hilbert16.RawPackets
