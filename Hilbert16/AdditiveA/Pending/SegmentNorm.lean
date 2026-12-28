import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
/-! # Mean value bound along a segment -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set

/- Proof sketch. `φ s = H (A + s (B - A))` has derivative `H' (γ s) * (B - A)` on `[0, 1]`
(chain rule through `Complex.ofReal`), of norm `≤ M ‖B - A‖`;
`norm_image_sub_le_of_norm_deriv_le_segment'` (or `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`)
on `Icc 0 1` gives `‖φ 1 - φ 0‖ ≤ M ‖B - A‖`. -/
/-- Mean value bound for a complex function along a segment. -/
theorem norm_sub_le_of_segment {H H' : ℂ → ℂ} {A B : ℂ} {M : ℝ}
    (hH : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt H (H' (A + (s : ℂ) * (B - A))) (A + (s : ℂ) * (B - A)))
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, ‖H' (A + (s : ℂ) * (B - A))‖ ≤ M) :
    ‖H B - H A‖ ≤ M * ‖B - A‖ := by
  let φ : ℝ → ℂ := fun s => H (A + (s : ℂ) * (B - A))
  have hγ (s : ℝ) :
      HasDerivAt (fun t : ℝ => A + (t : ℂ) * (B - A)) (B - A) s := by
    have hcast : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := by
      change HasDerivAt (fun t : ℝ => Complex.ofRealCLM t) (Complex.ofRealCLM 1) s
      exact Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    simpa using (hcast.mul_const (B - A)).const_add A
  have hφ : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ (H' (A + (s : ℂ) * (B - A)) * (B - A)) s := by
    intro s hs
    exact (hH s hs).comp s (hγ s)
  have hseg := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := φ) (f' := fun s => H' (A + (s : ℂ) * (B - A)) * (B - A))
    (C := M * ‖B - A‖)
    (fun s hs => (hφ s hs).hasDerivWithinAt)
    (fun s hs => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM s (Ico_subset_Icc_self hs)) (norm_nonneg _))
  simpa [φ] using hseg

end Hilbert16.AdditiveA
