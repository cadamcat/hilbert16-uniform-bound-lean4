import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
/-! # Real part of a primitive along a segment -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set

/- Proof sketch. `φ s = (μ (A + s (B - A))).re` has derivative `(μ' (γ s) * (B - A)).re`
on `[0, 1]` (chain rule through `Complex.ofReal`, then `HasDerivAt.real_of_complex`-style
`Complex.reCLM.hasFDerivAt.comp`). By `image_sub_le_mul_sub_of_deriv_le` (or
`Convex.image_sub_le_mul_sub_of_deriv_le`) on `Icc 0 1`, `φ 1 - φ 0 ≤ κ * (1 - 0)`. -/
/-- The real part of a primitive increases along a segment by at most the
bound of the real part of its directional derivative. -/
theorem re_sub_le_of_segment {μ μ' : ℂ → ℂ} {A B : ℂ} {κ : ℝ}
    (hμ : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt μ (μ' (A + (s : ℂ) * (B - A))) (A + (s : ℂ) * (B - A)))
    (hκ : ∀ s ∈ Icc (0 : ℝ) 1, (μ' (A + (s : ℂ) * (B - A)) * (B - A)).re ≤ κ) :
    (μ B - μ A).re ≤ κ := by
  let γ : ℝ → ℂ := fun s => A + (s : ℂ) * (B - A)
  let φ : ℝ → ℝ := fun s => (μ (γ s)).re
  have hγ (s : ℝ) : HasDerivAt γ (B - A) s := by
    dsimp [γ]
    have hcast : HasDerivAt (⇑Complex.ofRealCLM) 1 s := by
      have h := Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := s)
      simpa [Complex.ofReal_one] using h
    convert (hcast.mul_const (B - A)).const_add A using 1 <;>
      simp [Complex.ofRealCLM_apply]
  have hφ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt φ ((μ' (γ s) * (B - A)).re) s := by
    have hcomp := ((hμ s hs).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s (hγ s)
    have hreal := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hcomp
    convert hreal using 1 <;>
      simp [φ, γ, Function.comp_def, Complex.reCLM_apply, Complex.mul_re] <;> ring
  have hcont : ContinuousOn φ (Icc (0 : ℝ) 1) := by
    intro s hs
    exact (hφ s hs).continuousAt.continuousWithinAt
  let β : ℝ → ℝ := fun s => φ 0 + κ * s
  have hβ (s : ℝ) : HasDerivAt β κ s := by
    dsimp [β]
    have hlin : HasDerivAt (fun t : ℝ => κ * t) κ s := by
      simpa [mul_comm] using (hasDerivAt_id s).const_mul κ
    exact hlin.const_add (φ 0)
  have hβcont : ContinuousOn β (Icc (0 : ℝ) 1) := by
    change ContinuousOn (fun s => φ 0 + κ * s) (Icc (0 : ℝ) 1)
    exact continuousOn_const.add (continuousOn_const.mul continuousOn_id)
  have hmain : φ 1 ≤ β 1 :=
    image_le_of_deriv_right_le_deriv_boundary hcont
      (fun s hs => (hφ s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
      (by simp [β]) hβcont
      (fun s hs => (hβ s).hasDerivWithinAt)
      (fun s hs => hκ s (Ico_subset_Icc_self hs))
      (right_mem_Icc.2 zero_le_one)
  have hφ1 : φ 1 = (μ B).re := by
    simp [φ, γ]
  have hφ0 : φ 0 = (μ A).re := by
    simp [φ, γ]
  have hreal : (μ B).re ≤ (μ A).re + κ := by
    simpa [β, hφ1, hφ0] using hmain
  rw [Complex.sub_re]
  linarith

end Hilbert16.AdditiveA
