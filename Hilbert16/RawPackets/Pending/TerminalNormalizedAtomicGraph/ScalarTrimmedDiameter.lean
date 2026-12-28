import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ScalarInteriorDisplacement
/-! # Diameter of a passage after deleting its fast endpoint layers -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set

/-- One fixed elapsed action controls the entire remaining interval.
The bound is uniform over all pairs of times in that interval. -/
theorem scalar_trimmed_diameter (y : ℝ → ℝ) (L k D A : ℝ)
    (hk : 0 ≤ k) (hD : 0 ≤ D)
    (bound : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
      |y t-y s| ≤ D*(Real.exp (-k*L*s)+Real.exp (-k*L*(1-t))))
    (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hsl : A ≤ L*s) (hsr : A ≤ L*(1-s))
    (htl : A ≤ L*t) (htr : A ≤ L*(1-t)) :
    |y t-y s| ≤ 2*D*Real.exp (-k*A) := by
  have ordered (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
      (hsl : A ≤ L*s) (htr : A ≤ L*(1-t)) :
      |y t-y s| ≤ 2*D*Real.exp (-k*A) := by
    have hl : Real.exp (-k*L*s) ≤ Real.exp (-k*A) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hsl hk]
    have hr : Real.exp (-k*L*(1-t)) ≤ Real.exp (-k*A) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left htr hk]
    exact (bound s t hs hst ht).trans
      ((mul_le_mul_of_nonneg_left (add_le_add hl hr) hD).trans_eq (by ring))
  rcases le_total s t with h | h
  · exact ordered s t hs.1 h ht.2 hsl htr
  · rw [abs_sub_comm]
    exact ordered t s ht.1 h hs.2 htl hsr

end Hilbert16.RawPackets
